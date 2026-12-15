module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal

/-!
# Invariance of the normal crossing ideal under automorphisms

For a scheme `Y` over a field `k`, a divisor `D` on `Y` and `d : ℕ`, write `I_D ⊆ 𝒪_Y` for the
ideal sheaf of the reduced closed subscheme `Supp D`, `D^j(I_D)` for its `j`-th higher derivative
ideal over `k` (`Resolution.higherDerivativeIdeal`), and `𝒥_D = ∏_{j=1}^{d} D^j(I_D)` for the
normal crossing ideal of `D` (`DivisorWithCoeffs.normalCrossingIdeal`). Every automorphism
`γ : Y ≅ Y` over `k` with `γ⁻¹(Supp D) = Supp D` satisfies `γ⁻¹𝒥_D · 𝒪_Y = 𝒥_D`.

## Main results

* `DivisorWithCoeffs.comap_normalCrossingIdeal_eq_self`: for a divisor `D` on a scheme `Y` over a
  field `k` and an automorphism `γ` of `Y` over `k` with `γ⁻¹(Supp D) = Supp D`, the normal
  crossing ideal `𝒥_D` satisfies `γ⁻¹𝒥_D · 𝒪_Y = 𝒥_D`.

## Implementation notes

For an ideal sheaf `𝒥 ⊆ 𝒪_Y`, the inverse image ideal sheaf `γ⁻¹𝒥 · 𝒪_Y` is
`AlgebraicGeometry.Scheme.IdealSheafData.comap` along `γ.hom`. The normal crossing ideal is usually
considered for `Y` smooth over `k` of dimension `d ≥ 1` and `D` reduced;
`DivisorWithCoeffs.comap_normalCrossingIdeal_eq_self` holds for any scheme `Y` over `k`, any
`d : ℕ` and any divisor `D`.

## References

* [J. Kollár, *Lectures on resolution of singularities*, 3.73][kollar2007]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorWithCoeffs

section Helpers

open MMP.Resolution

/-- Conjugating a derivation by an algebra isomorphism. -/
private theorem exists_derivation_conj {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (δ : Derivation k A A) :
    ∃ δ' : Derivation k B B, ∀ a, δ' (e a) = e (δ a) := by
  refine ⟨Derivation.mk' (e.toLinearMap ∘ₗ δ.toLinearMap ∘ₗ e.symm.toLinearMap) ?_, ?_⟩
  · intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    simp
  · intro a
    simp

/-- The first derivative ideal is natural under algebra isomorphisms. -/
private theorem derivativeIdealOfRing_map_algEquiv {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (J : Ideal A) :
    derivativeIdealOfRing k (J.map e) = (derivativeIdealOfRing k J).map e := by
  unfold derivativeIdealOfRing
  rw [Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨δ', g, hg, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hg
    obtain ⟨δ, hδ⟩ := exists_derivation_conj e.symm δ'
    refine Ideal.subset_span ⟨_, ⟨δ, f, hf, rfl⟩, ?_⟩
    have := hδ (e f)
    simp only [AlgEquiv.symm_apply_apply] at this
    rw [this]
    simp
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨δ, f, hf, rfl⟩, rfl⟩
    obtain ⟨δ', hδ'⟩ := exists_derivation_conj e δ
    exact Ideal.subset_span ⟨δ', e f, Ideal.mem_map_of_mem _ hf, hδ' f⟩

private theorem appLE_congr_hom {Y Z : Scheme.{u}} {s s' : Y ⟶ Z} (h : s = s') (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ s ⁻¹ᵁ U) (e' : V ≤ s' ⁻¹ᵁ U) :
    s.appLE U V e = s'.appLE U V e' := by
  subst h; rfl

/-- The restriction isomorphism of an automorphism over `k` is `k`-linear. -/
private theorem appIso_algebraMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (U : Y.Opens) (c : k) :
    (γ.hom.appIso U).hom.hom
      (letI := MMP.Mori.sectionAlgebra sY (γ.hom ''ᵁ U); algebraMap k Γ(Y, γ.hom ''ᵁ U) c) =
      (letI := MMP.Mori.sectionAlgebra sY U; algebraMap k Γ(Y, U) c) := by
  have hle : U ≤ γ.hom ⁻¹ᵁ (γ.hom ''ᵁ U) := by rw [Scheme.Hom.preimage_image_eq]
  have h1 := Scheme.Hom.appLE_comp_appLE γ.hom sY ⊤ (γ.hom ''ᵁ U) U (by simp) hle
  have h2 := appLE_congr_hom hγ ⊤ U (by simp) (by simp)
  have h3 : (γ.hom.appIso U).hom = γ.hom.appLE (γ.hom ''ᵁ U) U hle := by
    simp only [Scheme.Hom.appIso_hom, Scheme.Hom.appLE]
    congr 1
  have h4 : (Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appLE sY ⊤ (γ.hom ''ᵁ U) (by simp) ≫
      γ.hom.appLE (γ.hom ''ᵁ U) U hle = (Scheme.ΓSpecIso (.of k)).inv ≫
      Scheme.Hom.appLE sY ⊤ U (by simp) := by
    rw [h1, h2]
  have h5 := congrArg (fun t => t.hom c) h4
  simp only [Category.assoc] at h5
  rw [h3]
  exact h5

private theorem comap_inv_eq_map {A B : CommRingCat.{u}} (e : A ≅ B) (J : Ideal A) :
    J.comap e.inv.hom = J.map e.hom.hom :=
  Ideal.comap_symm (I := J) e.commRingCatIsoToRingEquiv

/-- The affine open `γ(U)`. -/
private def imageOpen {Y : Scheme.{u}} (γ : Y ≅ Y) (U : Y.affineOpens) : Y.affineOpens :=
  ⟨γ.hom ''ᵁ U, U.2.image_of_isOpenImmersion γ.hom⟩

private theorem ideal_comap_hom {Y : Scheme.{u}} (γ : Y ≅ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (I.comap γ.hom).ideal U = (I.ideal (imageOpen γ U)).map (γ.hom.appIso U).hom.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, comap_inv_eq_map]
  rfl

/-- The `k`-algebra isomorphism `Γ(Y, γ(U)) ≃ Γ(Y, U)`. -/
private noncomputable def appAlgEquiv {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (U : Y.Opens) :
    letI := MMP.Mori.sectionAlgebra sY (γ.hom ''ᵁ U)
    letI := MMP.Mori.sectionAlgebra sY U
    Γ(Y, γ.hom ''ᵁ U) ≃ₐ[k] Γ(Y, U) :=
  letI := MMP.Mori.sectionAlgebra sY (γ.hom ''ᵁ U)
  letI := MMP.Mori.sectionAlgebra sY U
  AlgEquiv.ofRingEquiv (f := (γ.hom.appIso U).commRingCatIsoToRingEquiv)
    (appIso_algebraMap sY γ hγ U)

private theorem sectionDerivativeIdeal_comap {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    sectionDerivativeIdeal sY (I.comap γ.hom) U =
      (sectionDerivativeIdeal sY I (imageOpen γ U)).map (γ.hom.appIso U).hom.hom := by
  unfold sectionDerivativeIdeal
  rw [ideal_comap_hom]
  letI := MMP.Mori.sectionAlgebra sY (γ.hom ''ᵁ U)
  letI := MMP.Mori.sectionAlgebra sY U.1
  exact derivativeIdealOfRing_map_algEquiv (appAlgEquiv sY γ hγ U.1) _

private theorem image_preimage_iso {Y : Scheme.{u}} (γ : Y ≅ Y) (W : Y.Opens) :
    γ.hom ''ᵁ (γ.hom ⁻¹ᵁ W) = W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hx
  · intro y hy
    refine ⟨γ.inv y, ?_, ?_⟩
    · show γ.hom (γ.inv y) ∈ W
      simpa using hy
    · simp

private theorem map_le_map_iff_of_bijective {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (h : Function.Bijective φ) (I J : Ideal A) : I.map φ ≤ J.map φ ↔ I ≤ J := by
  constructor
  · intro H
    have := Ideal.comap_mono (f := φ) H
    rwa [Ideal.comap_map_of_bijective φ h, Ideal.comap_map_of_bijective φ h] at this
  · exact Ideal.map_mono

private theorem bijective_appIso {Y : Scheme.{u}} (γ : Y ≅ Y) (U : Y.Opens) :
    Function.Bijective (γ.hom.appIso U).hom.hom :=
  (γ.hom.appIso U).commRingCatIsoToRingEquiv.bijective

private theorem comap_comap_inv {Y : Scheme.{u}} (γ : Y ≅ Y) (I : Y.IdealSheafData) :
    (I.comap γ.hom).comap γ.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_inv_comap {Y : Scheme.{u}} (γ : Y ≅ Y) (I : Y.IdealSheafData) :
    (I.comap γ.inv).comap γ.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]

/-- Pulling back ideal sheaves along an automorphism is an order automorphism. -/
private noncomputable def comapEquiv {Y : Scheme.{u}} (γ : Y ≅ Y) : Y.IdealSheafData ≃o Y.IdealSheafData where
  toFun I := I.comap γ.hom
  invFun I := I.comap γ.inv
  left_inv := comap_comap_inv γ
  right_inv := comap_inv_comap γ
  map_rel_iff' := by
    intro I J
    refine ⟨fun h => ?_, fun h => Scheme.IdealSheafData.comap_mono _ h⟩
    have h' : I.comap γ.hom ≤ J.comap γ.hom := h
    have h2 : (I.comap γ.hom).comap γ.inv ≤ (J.comap γ.hom).comap γ.inv :=
      Scheme.IdealSheafData.comap_mono γ.inv h'
    rwa [comap_comap_inv, comap_comap_inv] at h2

private theorem comap_derivativeIdeal {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (I : Y.IdealSheafData) :
    (derivativeIdeal sY I).comap γ.hom = derivativeIdeal sY (I.comap γ.hom) := by
  have key : ∀ J : Y.IdealSheafData,
      (∀ W : Y.affineOpens, sectionDerivativeIdeal sY I W ≤ J.ideal W) ↔
      ∀ U : Y.affineOpens, sectionDerivativeIdeal sY (I.comap γ.hom) U ≤
        (J.comap γ.hom).ideal U := by
    intro J
    simp_rw [sectionDerivativeIdeal_comap sY γ hγ, ideal_comap_hom]
    constructor
    · intro h U
      exact Ideal.map_mono (h _)
    · intro h W
      have e : imageOpen γ ⟨γ.hom ⁻¹ᵁ W.1, W.2.preimage γ.hom⟩ = W :=
        Subtype.ext (image_preimage_iso γ W.1)
      have := (map_le_map_iff_of_bijective _ (bijective_appIso γ _) _ _).mp
        (h ⟨γ.hom ⁻¹ᵁ W.1, W.2.preimage γ.hom⟩)
      have gen : ∀ A B : Y.affineOpens, A = B →
          sectionDerivativeIdeal sY I A ≤ J.ideal A → sectionDerivativeIdeal sY I B ≤ J.ideal B := by
        rintro A B rfl
        exact id
      exact gen _ _ e this
  let c := comapEquiv γ
  show c (derivativeIdeal sY I) = _
  unfold derivativeIdeal
  rw [OrderIso.map_sInf, ← sInf_image]
  congr 1
  ext J'
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact (key J).mp hJ
  · intro hJ'
    refine ⟨c.symm J', ?_, c.apply_symm_apply J'⟩
    rw [key]
    intro U
    have h2 : (c.symm J').comap γ.hom = J' := c.apply_symm_apply J'
    rw [h2]
    exact hJ' U

private theorem comap_higherDerivativeIdeal {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (I : Y.IdealSheafData) (j : ℕ) :
    (higherDerivativeIdeal sY I j).comap γ.hom = higherDerivativeIdeal sY (I.comap γ.hom) j := by
  induction j with
  | zero => rfl
  | succ n ih => rw [higherDerivativeIdeal_succ, higherDerivativeIdeal_succ,
      comap_derivativeIdeal sY γ hγ, ih]

private theorem comap_mul_iso {Y : Scheme.{u}} (γ : Y ≅ Y) (I J : Y.IdealSheafData) :
    (I * J).comap γ.hom = I.comap γ.hom * J.comap γ.hom := by
  apply Scheme.IdealSheafData.ext
  rw [Scheme.IdealSheafData.ideal_mul (I.comap γ.hom)]
  funext U
  simp only [Pi.mul_apply, ideal_comap_hom, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.map_mul _ _ _

private theorem comap_vanishingIdeal_iso {Y : Scheme.{u}} (γ : Y ≅ Y)
    (Z : TopologicalSpace.Closeds Y) (hZ : γ.hom ⁻¹' (Z : Set Y) = Z) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap γ.hom =
      Scheme.IdealSheafData.vanishingIdeal Z := by
  have hs : ∀ x, x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support ↔ x ∈ Z := fun x => by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have hsupp : ∀ (f : Y ⟶ Y) (I : Y.IdealSheafData) (x : Y),
      x ∈ (I.comap f).support ↔ f x ∈ I.support := fun f I x => by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hZ' : ∀ x, γ.hom x ∈ Z ↔ x ∈ Z := fun x => Set.ext_iff.mp hZ x
  apply le_antisymm
  · apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    intro x hx
    rw [hsupp, hs]
    exact (hZ' x).mpr hx
  · have : (comapEquiv γ).symm (Scheme.IdealSheafData.vanishingIdeal Z) ≤
        Scheme.IdealSheafData.vanishingIdeal Z := by
      apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
      intro x hx
      show x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).comap γ.inv).support
      rw [hsupp, hs]
      have h1 : γ.hom (γ.inv x) = x := by simp
      apply (hZ' _).mp
      rw [h1]
      exact hx
    exact (OrderIso.symm_apply_le _).mp this

end Helpers

/-- For an automorphism `γ` of a `k`-scheme `Y` with `γ⁻¹(Supp D) = Supp D`, the normal
crossing ideal `𝒥_D` is `γ`-invariant: `γ⁻¹𝒥_D · 𝒪_Y = 𝒥_D`. -/
@[mmp "lem_tsr_res2_snc_ideal_invariant"]
public theorem comap_normalCrossingIdeal_eq_self {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y) (d : ℕ)
    (γ : Y ≅ Y) (hγ : γ.hom ≫ sY = sY) (hD : γ.hom ⁻¹' (D.supp : Set Y) = D.supp) :
    (D.normalCrossingIdeal sY d).comap γ.hom = D.normalCrossingIdeal sY d := by
  let c : Y.IdealSheafData →* Y.IdealSheafData :=
    { toFun := fun I => I.comap γ.hom
      map_one' := by
        rw [Scheme.IdealSheafData.one_eq_top]
        exact Scheme.IdealSheafData.comap_top _
      map_mul' := comap_mul_iso γ }
  have h1 : (D.suppIdeal).comap γ.hom = D.suppIdeal :=
    comap_vanishingIdeal_iso γ D.supp hD
  unfold normalCrossingIdeal
  show c _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  show (MMP.Resolution.higherDerivativeIdeal sY D.suppIdeal j).comap γ.hom = _
  rw [comap_higherDerivativeIdeal sY γ hγ, h1]

end MMP.Mori.DivisorWithCoeffs
