module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale

/-!
# Affine log smooth schemes are of finite type

Let `(B, D_B)` be a base over a field `k` and `(S, D_S, f)` a log smooth `B`-scheme
(`IsLogSmoothOver`) with `S` affine. Then the ring of global functions `𝒪(S)` is a finitely
generated `k`-algebra. Every point of `S` lies in the image of an étale morphism `U → S` from a
toroidal chart (`ToroidalChartOverBase`), whose source is locally of finite type over `k`; since
`S` is quasi-compact, finitely many of these images cover `S`, and being of finite type descends
along the resulting faithfully flat étale covering.

## Main results

* `IsLogSmoothOver.finiteType_appTop`: `𝒪(S)` is a finitely generated `k`-algebra.

## Implementation notes

* The `k`-algebra structure on `𝒪(S) = Γ(S, ⊤)` is the ring homomorphism
  `k ≅ Γ(Spec k, ⊤) → Γ(S, ⊤)` given by the structure morphism `f ≫ sB : S ⟶ Spec k`, and
  "finitely generated" is `RingHom.FiniteType` of it.
* The base field is an arbitrary field `k`, and the base `(B, D_B)` need not be an SNC base over
  `ℂ` (`IsSNCBase`): the argument only uses that the charts are locally of finite type over `k`, so
  no hypothesis on `B` is used beyond `[LocallyOfFiniteType sB]`.
* The covering argument is carried out on affine opens: a point of an affine open `V ⊆ S` has a
  basic neighbourhood `D(g)` contained in the image of an affine open of a chart source, and
  `Γ(S, D(g))` is of finite type by étale faithfully flat descent; finitely many such `D(g)` span
  `V`.
* Étale faithfully flat descent of finite type: if `A → B` is étale and faithfully flat and `B` is
  of finite type over `k`, then so is `A`. It is proved by writing `B` as the base change of an
  étale algebra `B₀` over a finitely generated subalgebra `A₀ ⊆ A`, enlarging `A₀` to a finitely
  generated `A₁` over which `A₁ ⊗ B₀` is faithfully flat, and descending along `A₁ → A₁ ⊗ B₀`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP

/-- Primes of `S` and `T` over a common prime of `R` have a common lift to `S ⊗[R] T`. -/
private theorem exists_prime_tensor {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (q : PrimeSpectrum S) (P : PrimeSpectrum T)
    (h : PrimeSpectrum.comap (algebraMap R S) q = PrimeSpectrum.comap (algebraMap R T) P) :
    ∃ w : PrimeSpectrum (S ⊗[R] T),
      PrimeSpectrum.comap (algebraMap S (S ⊗[R] T)) w = q := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap R T))) (x := (q : Spec (.of S)))
    (y := (P : Spec (.of T))) h
  refine ⟨(pullbackSpecIso R S T).hom z, ?_⟩
  have := congrArg (fun F => F z) (pullbackSpecIso_hom_fst R S T)
  simp only [Scheme.Hom.comp_apply] at this
  rw [hz1] at this
  exact this

/-- The base change of a flat algebra whose image on spectra is the complement of `V(I)` is
faithfully flat as soon as `I` generates the unit ideal. -/
private theorem faithfullyFlat_tensor {A₀ A₁ B₀ : Type u} [CommRing A₀] [CommRing A₁]
    [CommRing B₀] [Algebra A₀ A₁] [Algebra A₀ B₀] [Module.Flat A₀ B₀] (I : Ideal A₀)
    (hI : (Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀)))ᶜ = PrimeSpectrum.zeroLocus I)
    (h1 : Ideal.map (algebraMap A₀ A₁) I = ⊤) :
    Module.FaithfullyFlat A₁ (A₁ ⊗[A₀] B₀) := by
  haveI : Module.Flat A₁ (A₁ ⊗[A₀] B₀) := Module.Flat.baseChange A₀ A₁ B₀
  refine Module.FaithfullyFlat.of_comap_surjective ?_
  intro q
  have hq : PrimeSpectrum.comap (algebraMap A₀ A₁) q ∈
      Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀)) := by
    by_contra hn
    have hz : PrimeSpectrum.comap (algebraMap A₀ A₁) q ∈
        PrimeSpectrum.zeroLocus (I : Set A₀) := by
      rw [← hI]; exact hn
    have : Ideal.map (algebraMap A₀ A₁) I ≤ q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact hz
    rw [h1] at this
    exact q.isPrime.ne_top (top_le_iff.1 this)
  obtain ⟨P, hP⟩ := hq
  exact exists_prime_tensor (R := A₀) q P hP.symm

private theorem exists_ringEquiv_tensor {A₀ A₁ A B B₀ : Type u} [CommRing A₀] [CommRing A₁]
    [CommRing A] [CommRing B] [CommRing B₀] [Algebra A₀ A] [Algebra A₀ A₁] [Algebra A₁ A]
    [IsScalarTower A₀ A₁ A] [Algebra A₀ B₀] [Algebra A B] (e : B ≃ₐ[A] A ⊗[A₀] B₀) :
    ∃ Φ : B ≃+* ((A₁ ⊗[A₀] B₀) ⊗[A₁] A),
      ∀ a : A, Φ (algebraMap A B a) = (1 : A₁ ⊗[A₀] B₀) ⊗ₜ[A₁] a := by
  let E2 : A ⊗[A₀] B₀ ≃ₐ[A] A ⊗[A₁] (A₁ ⊗[A₀] B₀) :=
    (Algebra.TensorProduct.cancelBaseChange A₀ A₁ A A B₀).symm
  let E3 : A ⊗[A₁] (A₁ ⊗[A₀] B₀) ≃ₐ[A₁] (A₁ ⊗[A₀] B₀) ⊗[A₁] A :=
    Algebra.TensorProduct.comm A₁ A (A₁ ⊗[A₀] B₀)
  refine ⟨e.toRingEquiv.trans (E2.toRingEquiv.trans E3.toRingEquiv), fun a => ?_⟩
  have s1 : e (algebraMap A B a) = algebraMap A (A ⊗[A₀] B₀) a := AlgEquiv.commutes e a
  have s2 : E2 (algebraMap A (A ⊗[A₀] B₀) a) = algebraMap A (A ⊗[A₁] (A₁ ⊗[A₀] B₀)) a :=
    AlgEquiv.commutes E2 a
  have s3 : E3 (algebraMap A (A ⊗[A₁] (A₁ ⊗[A₀] B₀)) a) = (1 : A₁ ⊗[A₀] B₀) ⊗ₜ[A₁] a := by
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp [E3]
  show E3 (E2 (e (algebraMap A B a))) = _
  rw [s1, s2, s3]

/-- Descent step: if `B ≅ A ⊗[A₀] B₀` is of finite type over `k` and `A₁ → A₁ ⊗[A₀] B₀` is
faithfully flat, then `A` is of finite type over `A₁`. -/
private theorem finiteType_of_tensor {k A₀ A₁ A B B₀ : Type u} [CommRing k] [CommRing A₀]
    [CommRing A₁] [CommRing A] [CommRing B] [CommRing B₀] [Algebra A₀ A] [Algebra A₀ A₁]
    [Algebra A₁ A] [IsScalarTower A₀ A₁ A] [Algebra A₀ B₀] [Algebra A B] [Algebra k A₁]
    [Algebra k A] [Algebra k B] [IsScalarTower k A₁ A] [IsScalarTower k A B]
    [Algebra.FiniteType k B] [Module.FaithfullyFlat A₁ (A₁ ⊗[A₀] B₀)]
    (e : B ≃ₐ[A] A ⊗[A₀] B₀) : Algebra.FiniteType A₁ A := by
  obtain ⟨Φ, hΦ⟩ := exists_ringEquiv_tensor (A₁ := A₁) e
  let κ : k →+* (A₁ ⊗[A₀] B₀) := (algebraMap A₁ (A₁ ⊗[A₀] B₀)).comp (algebraMap k A₁)
  have hcomp : (algebraMap (A₁ ⊗[A₀] B₀) ((A₁ ⊗[A₀] B₀) ⊗[A₁] A)).comp κ =
      (Φ : B →+* _).comp (algebraMap k B) := by
    refine RingHom.ext fun c => ?_
    have hA : algebraMap k B c = algebraMap A B (algebraMap k A c) :=
      IsScalarTower.algebraMap_apply k A B c
    have h4 : (algebraMap (A₁ ⊗[A₀] B₀) ((A₁ ⊗[A₀] B₀) ⊗[A₁] A)) (κ c) =
        (1 : A₁ ⊗[A₀] B₀) ⊗ₜ[A₁] (algebraMap k A c) := by
      simp only [κ, RingHom.comp_apply]
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul, ← IsScalarTower.algebraMap_apply k A₁ A]
    rw [RingHom.comp_apply, h4, RingHom.comp_apply, hA]
    exact (hΦ _).symm
  have hC : Algebra.FiniteType (A₁ ⊗[A₀] B₀) ((A₁ ⊗[A₀] B₀) ⊗[A₁] A) := by
    refine RingHom.finiteType_algebraMap.1 ?_
    refine RingHom.FiniteType.of_comp_finiteType (f := κ) ?_
    rw [hcomp]
    have h1 : (Φ : B →+* ((A₁ ⊗[A₀] B₀) ⊗[A₁] A)).FiniteType :=
      RingHom.FiniteType.of_surjective _ Φ.surjective
    have h2 : (algebraMap k B).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
    exact h1.comp h2
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat (A₁ ⊗[A₀] B₀)

/-- If `1 = ∑ cᵢ * xᵢ` in `A` with `xᵢ` in the image of an ideal `I` of `A₀`, then `I` generates
the unit ideal in the subalgebra of `A` generated over `A₀` by the `cᵢ`. -/
private theorem map_adjoin_eq_top {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (I : Ideal A₀) {n : ℕ} (c : Fin n → A) (x : Fin n → A₀) (hxI : ∀ i, x i ∈ I)
    (hg : ∑ i, c i * algebraMap A₀ A (x i) = 1) :
    Ideal.map (algebraMap A₀ (Algebra.adjoin A₀ (Set.range c))) I = ⊤ := by
  let A₁ : Subalgebra A₀ A := Algebra.adjoin A₀ (Set.range c)
  rw [Ideal.eq_top_iff_one]
  let ci : Fin n → A₁ := fun i => ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : (1 : A₁) = ∑ i, ci i * algebraMap A₀ A₁ (x i) := by
    apply Subtype.val_injective
    have hs : (∑ i, ci i * algebraMap A₀ A₁ (x i) : A₁).1 =
        ∑ i, (ci i * algebraMap A₀ A₁ (x i) : A₁).1 :=
      map_sum A₁.val _ _
    rw [hs]
    exact hg.symm
  rw [this]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hxI i))

/-- **Descent of finite type along a faithfully flat étale algebra.** If `A → B` is étale and
faithfully flat and `B` is a finitely generated `k`-algebra, so is `A`. -/
private theorem finiteType_of_etale_faithfullyFlat {k A B : Type u} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] [Module.FaithfullyFlat A B] [Algebra.FiniteType k B] :
    Algebra.FiniteType k A := by
  obtain ⟨A₀, B₀, _, _, hA₀, hét, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg k A B
  let ι : B₀ →+* B := (e.symm : A ⊗[A₀] B₀ →ₐ[A] B).toRingHom.comp
    (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] A ⊗[A₀] B₀).toRingHom
  have hι : ι.comp (algebraMap A₀ B₀) = (algebraMap A B).comp (algebraMap A₀ A) := by
    ext a₀
    simp only [ι, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    have h : (1 : A) ⊗ₜ[A₀] algebraMap A₀ B₀ a₀ =
        algebraMap A (A ⊗[A₀] B₀) (algebraMap A₀ A a₀) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    rw [h]
    exact AlgEquiv.commutes e.symm _
  haveI : Module.Flat A₀ B₀ := inferInstance
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀))) := by
    have := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A₀) (S := B₀)
    simpa using this _ isOpen_univ
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hU.isClosed_compl
  have hItop : Ideal.map (algebraMap A₀ A) I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B)
      (⟨m, hm.isPrime⟩ : PrimeSpectrum A)
    have h1 : PrimeSpectrum.comap (algebraMap A₀ B₀) (PrimeSpectrum.comap ι Q) =
        PrimeSpectrum.comap (algebraMap A₀ A) ⟨m, hm.isPrime⟩ := by
      rw [← hQ, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hι]
    have h2 : PrimeSpectrum.comap (algebraMap A₀ A) ⟨m, hm.isPrime⟩ ∈
        PrimeSpectrum.zeroLocus (I : Set A₀) := by
      intro x hx
      exact hle (Ideal.mem_map_of_mem _ hx)
    rw [← hI] at h2
    exact h2 ⟨_, h1⟩
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1
    (show (1 : A) ∈ Ideal.span (algebraMap A₀ A '' (I : Set A₀)) by
      have : (1 : A) ∈ Ideal.map (algebraMap A₀ A) I := hItop ▸ Submodule.mem_top
      exact this)
  have hgI : ∀ i, ∃ x ∈ I, algebraMap A₀ A x = (g i : A) := fun i => (g i).2
  choose x hxI hxg using hgI
  let A₁ : Subalgebra A₀ A := Algebra.adjoin A₀ (Set.range c)
  have hA₁fg : A₁.FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range c, rfl⟩
  haveI : Algebra.FiniteType A₀ A₁ := (Subalgebra.fg_iff_finiteType _).1 hA₁fg
  haveI : Algebra.FiniteType k A₀ := (Subalgebra.fg_iff_finiteType _).1 hA₀
  haveI : Algebra.FiniteType k A₁ := Algebra.FiniteType.trans (S := A₀) inferInstance inferInstance
  have hmap : Ideal.map (algebraMap A₀ A₁) I = ⊤ :=
    map_adjoin_eq_top I c x hxI (by simpa [hxg] using hg)
  haveI : Module.FaithfullyFlat A₁ (A₁ ⊗[A₀] B₀) := faithfullyFlat_tensor I hI hmap
  haveI : Algebra.FiniteType A₁ A := finiteType_of_tensor (k := k) (A₁ := A₁) e
  exact Algebra.FiniteType.trans (S := A₁) inferInstance inferInstance

/-- If `φ : U ⟶ W` is étale, `U` is locally of finite type over `k`, and an affine open
`V' ⊆ φ⁻¹ V` of `U` covers the affine open `V` of `W`, then `Γ(W, V)` is a finitely generated
`k`-algebra. -/
private theorem finiteType_of_surjective_etale {k : Type u} [Field k] {W U : Scheme.{u}}
    (sW : W ⟶ Spec (.of k)) (φ : U ⟶ W) [Etale φ] [LocallyOfFiniteType (φ ≫ sW)]
    (V : W.affineOpens) (V' : U.affineOpens) (hVV' : V'.1 ≤ φ ⁻¹ᵁ V.1)
    (hsurj : ∀ y ∈ V.1, ∃ x ∈ V'.1, φ x = y) :
    letI := Mori.sectionAlgebra sW V.1
    Algebra.FiniteType k Γ(W, V.1) := by
  letI := Mori.sectionAlgebra sW V.1
  letI := Mori.sectionAlgebra (φ ≫ sW) V'.1
  letI : Algebra Γ(W, V.1) Γ(U, V'.1) := (φ.appLE V.1 V'.1 hVV').hom.toAlgebra
  haveI : IsScalarTower k Γ(W, V.1) Γ(U, V'.1) := isScalarTower_sections sW φ V.1 V'.1 hVV'
  haveI : Algebra.FiniteType k Γ(U, V'.1) := finiteType_sections sW φ V'
  haveI : Algebra.Etale Γ(W, V.1) Γ(U, V'.1) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.appLE @Etale φ inferInstance V V' hVV')
  haveI : Module.Flat Γ(W, V.1) Γ(U, V'.1) := inferInstance
  haveI : Module.FaithfullyFlat Γ(W, V.1) Γ(U, V'.1) := by
    have hV : IsAffineOpen V.1 := V.2
    have hV' : IsAffineOpen V'.1 := V'.2
    refine Module.FaithfullyFlat.of_comap_surjective ?_
    intro q
    have hmem : hV.fromSpec q ∈ V.1 := hV.range_fromSpec.subset ⟨q, rfl⟩
    obtain ⟨x, hx, hxq⟩ := hsurj (hV.fromSpec q) hmem
    let q' : Spec Γ(U, V'.1) := hV'.primeIdealOf ⟨x, hx⟩
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec φ hV hV' hVV'
    have h3 : hV.fromSpec ((Spec.map (φ.appLE V.1 V'.1 hVV')) q') = φ (hV'.fromSpec q') :=
      congrArg (fun F => F q') h1
    have h4 : hV'.fromSpec q' = x := hV'.fromSpec_primeIdealOf ⟨x, hx⟩
    refine ⟨q', ?_⟩
    exact Scheme.Hom.injective hV.fromSpec (h3.trans ((congrArg φ h4).trans hxq))
  exact finiteType_of_etale_faithfullyFlat (k := k) (A := Γ(W, V.1)) (B := Γ(U, V'.1))

section Local

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Every point of an affine open of a log smooth scheme has a basic neighbourhood whose ring of
sections is a finitely generated `k`-algebra. -/
private theorem IsLogSmoothOver.exists_basicOpen_finiteType (hW : IsLogSmoothOver sB DB f DW)
    (V : W.affineOpens) (w : W) (hw : w ∈ V.1) :
    ∃ g : Γ(W, V.1), w ∈ W.basicOpen g ∧
      letI := Mori.sectionAlgebra (f ≫ sB) (W.basicOpen g)
      Algebra.FiniteType k Γ(W, W.basicOpen g) := by
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  haveI := c.etale_φ
  haveI : LocallyOfFiniteType (c.φ ≫ (f ≫ sB)) := c.locallyOfFiniteType
  obtain ⟨x, hx⟩ := c.mem_range
  have hxV : x ∈ c.φ ⁻¹ᵁ V.1 := by
    show c.φ x ∈ V.1
    rw [hx]; exact hw
  obtain ⟨V'', hV'', hxV'', hsub⟩ := exists_isAffineOpen_mem_and_subset hxV
  have hle : V'' ≤ c.φ ⁻¹ᵁ V.1 := fun y hy => hsub hy
  let O : W.Opens := ⟨c.φ.base '' V'', isOpenMap_of_etale c.φ _ V''.isOpen⟩
  have hwO : w ∈ O := ⟨x, hxV'', hx⟩
  have hV : IsAffineOpen V.1 := V.2
  obtain ⟨g, hgO, hwg⟩ := hV.exists_basicOpen_le (V := O) ⟨w, hwO⟩ hw
  refine ⟨g, hwg, ?_⟩
  let h : Γ(c.U, V'') := c.φ.appLE V.1 V'' hle g
  have hUg_eq : c.U.basicOpen h = V'' ⊓ c.φ ⁻¹ᵁ W.basicOpen g := by
    rw [Scheme.preimage_basicOpen]
    exact Scheme.basicOpen_res c.U (c.φ.app V.1 g) (homOfLE hle).op
  have hsub2 : c.U.basicOpen h ≤ c.φ ⁻¹ᵁ W.basicOpen g := hUg_eq ▸ inf_le_right
  let Vg : W.affineOpens := ⟨W.basicOpen g, hV.basicOpen g⟩
  let Ug : c.U.affineOpens := ⟨c.U.basicOpen h, hV''.basicOpen h⟩
  have hsurj : ∀ y ∈ Vg.1, ∃ x' ∈ Ug.1, c.φ x' = y := by
    intro y hy
    obtain ⟨x', hx', hx'y⟩ := hgO hy
    refine ⟨x', ?_, hx'y⟩
    show x' ∈ c.U.basicOpen h
    rw [hUg_eq]
    exact ⟨hx', by show c.φ x' ∈ W.basicOpen g; rw [hx'y]; exact hy⟩
  exact finiteType_of_surjective_etale (f ≫ sB) c.φ Vg Ug hsub2 hsurj

/-- The ring of sections over an affine open of a log smooth scheme is a finitely generated
`k`-algebra. -/
private theorem IsLogSmoothOver.finiteType_sections' (hW : IsLogSmoothOver sB DB f DW)
    (V : W.affineOpens) :
    letI := Mori.sectionAlgebra (f ≫ sB) V.1
    Algebra.FiniteType k Γ(W, V.1) := by
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  have hV : IsAffineOpen V.1 := V.2
  let s : Set Γ(W, V.1) := {g | letI := Mori.sectionAlgebra (f ≫ sB) (W.basicOpen g)
    Algebra.FiniteType k Γ(W, W.basicOpen g)}
  have hspan : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let p : PrimeSpectrum Γ(W, V.1) := ⟨m, hm.isPrime⟩
    have hw : hV.fromSpec p ∈ V.1 := hV.range_fromSpec.subset ⟨p, rfl⟩
    obtain ⟨g, hwg, hgood⟩ := hW.exists_basicOpen_finiteType V _ hw
    have hgm : g ∈ m := hle (Ideal.subset_span hgood)
    have : p ∈ PrimeSpectrum.basicOpen g := by
      have h1 := hV.fromSpec_preimage_basicOpen g
      have h2 : (p : Spec Γ(W, V.1)) ∈ (hV.fromSpec ⁻¹ᵁ W.basicOpen g) := hwg
      rw [h1] at h2
      exact h2
    exact this hgm
  have hf : (algebraMap k Γ(W, V.1)).FiniteType := by
    refine RingHom.finiteType_ofLocalizationSpanTarget _ s hspan fun g => ?_
    letI := Mori.sectionAlgebra (f ≫ sB) (W.basicOpen g.1)
    haveI := isScalarTower_basicOpen (f ≫ sB) V.1 g.1
    haveI : IsLocalization.Away (g : Γ(W, V.1)) Γ(W, W.basicOpen g.1) :=
      hV.isLocalization_basicOpen g.1
    let e : Γ(W, W.basicOpen g.1) ≃ₐ[Γ(W, V.1)] Localization.Away (g : Γ(W, V.1)) :=
      (IsLocalization.algEquiv (Submonoid.powers g.1) (Localization.Away g.1)
        Γ(W, W.basicOpen g.1)).symm
    have h1 : (algebraMap k Γ(W, W.basicOpen g.1)).FiniteType :=
      RingHom.finiteType_algebraMap.2 g.2
    have h2 : ((e.toRingEquiv : Γ(W, W.basicOpen g.1) →+*
        Localization.Away (g : Γ(W, V.1)))).FiniteType :=
      RingHom.FiniteType.of_surjective _ e.toRingEquiv.surjective
    have h3 := h2.comp h1
    convert h3 using 1
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k Γ(W, V.1) Γ(W, W.basicOpen g.1)]
    exact (AlgEquiv.commutes e _).symm
  exact RingHom.finiteType_algebraMap.1 hf

end Local

/-- **Affine log smooth `B`-schemes are of finite type.** If `(S, D_S, f)` is a log smooth
`B`-scheme, `B` is locally of finite type over `k` and `S` is affine, then `𝒪(S)` is a finitely
generated `k`-algebra via the structure morphism `f ≫ sB : S ⟶ Spec k`. -/
@[mmp "lem_tzn1_qt_slice_pullback_finite_type"]
public theorem IsLogSmoothOver.finiteType_appTop {k : Type u} [Field k] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {DB : Mori.Divisor B} {f : S ⟶ B}
    {DS : S.IdealSheafData} (hS : IsLogSmoothOver sB DB f DS) [IsAffine S] :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sB).appTop).hom.FiniteType := by
  have h := hS.finiteType_sections' ⟨⊤, isAffineOpen_top S⟩
  letI := Mori.sectionAlgebra (f ≫ sB) (⊤ : S.Opens)
  have h2 : (algebraMap k Γ(S, (⊤ : S.Opens))).FiniteType := RingHom.finiteType_algebraMap.2 h
  have e1 : (f ≫ sB).appLE ⊤ ⊤ (by simp) = (f ≫ sB).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have e2 : algebraMap k Γ(S, (⊤ : S.Opens)) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sB).appTop).hom := by
    rw [← e1]
    rfl
  rw [← e2]
  exact h2

end MMP
