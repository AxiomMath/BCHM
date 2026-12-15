module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalAntiampleDivisor

/-!
Helpers of card `lem_bsl_b_to_c_smooth_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_b_to_c_smooth_model` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_b_to_c_smooth_model

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
open TopologicalSpace MMP.Resolution




section Aux



open Proof_lem_km2c_exceptional_set_pure_codim_one in

/-- A log resolution of `(X, Δ)` is a log resolution of `(X, D)` for every boundary `D` with the
same components as `Δ`. -/
theorem isLogResolution_of_forall_coeff_ne_zero_iff {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [LocallyOfFiniteType sX] [CompactSpace X]
    (hX : IsNormalVariety ℂ sX) {n : ℕ} (hn : topologicalKrullDim X = n) {Δ D : RDivisor X}
    {Y : Scheme.{0}} {f : Y ⟶ X} (hres : MMP.Flips.IsLogResolution sX Δ f)
    (hD : IsBoundary D) (hsupp : ∀ P, D.coeff P ≠ 0 ↔ Δ.coeff P ≠ 0) :
    MMP.Flips.IsLogResolution sX D f := by
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G, h01, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  refine ⟨⟨hlv.isNormalVariety, hD⟩, hYvar, hYsm, hfp, hf, G, h01, fun P => ?_, hGsnc⟩
  rw [hGiff P]
  by_cases hE : IsExceptionalPrimeDivisor sX f P
  · simp [hE]
  · have : IsSeparated sX := hX.1.toIsSeparated
    have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
    have : IsSeparated (X ↘ ⊤_ Scheme) := by
      rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    have : IsSeparated (Y ↘ ⊤_ Scheme) := by
      rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    obtain ⟨Q, hQ, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
    have hQ' : ∀ D : RDivisor X, birationalInverseTransform f hf D P = D Q := fun D =>
      MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
        (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hQ)
        (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
          ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hQ)) D
    simp only [hE, or_false, DivisorWithCoeffs.coeff_apply, hQ']
    exact (hsupp Q).symm

/-- Every nonzero rational `1`-canonical form is a nonzero rational top form. -/
theorem exists_toPluriForms_eq_aux {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {τ : RationalPluriForms sX n 1} (hτ : τ ≠ 0) :
    ∃ ω : RationalTopForms sX n, ω ≠ 0 ∧ ω.toPluriForms sX = τ := by
  letI := functionFieldAlgebra sX
  have hω : RationalTopForms.toPluriForms sX (PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ : RationalTopForms sX n) = τ := by
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ) = τ
    rw [← PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1))]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨_, fun h0 => hτ ?_, hω⟩
  rw [← hω, h0]
  change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
    (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
  exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl


open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
theorem coeff_reducedDivisor_eq_aux {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : MMP.Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : MMP.Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]


/-- A positive multiple of a relatively ample `ℝ`-divisor is relatively ample. -/
theorem isRelativelyAmple_smul_aux {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

/-- Positive scalars below one that make a multiple of `g` small against `η F` on the support
of `F`. -/
theorem exists_pos_le_one_forall_mul_le {α : Type*} (g F : α →₀ ℝ) {η : ℝ} (hη : 0 < η)
    (hF : ∀ a, 0 ≤ F a) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a, 0 < F a → t * g a ≤ η * F a := by
  classical
  have key : ∀ (s : Finset α) (r : α → ℝ), (∀ a ∈ s, 0 < r a) →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a ∈ s, t ≤ r a := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro r _; exact ⟨1, one_pos, le_rfl, fun a ha => absurd ha (by simp)⟩
    | insert a s ha ih =>
      intro r hr
      obtain ⟨t, ht0, ht1, htr⟩ := ih r (fun b hb => hr b (Finset.mem_insert_of_mem hb))
      refine ⟨min t (r a), lt_min ht0 (hr a (Finset.mem_insert_self _ _)),
        (min_le_left _ _).trans ht1, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (htr b hb)
  obtain ⟨t, ht0, ht1, htr⟩ := key g.support
    (fun a => if 0 < F a ∧ 0 < g a then η * F a / g a else 1) (fun a _ => by
      by_cases h : 0 < F a ∧ 0 < g a
      · rw [if_pos h]; exact div_pos (mul_pos hη h.1) h.2
      · rw [if_neg h]; exact one_pos)
  refine ⟨t, ht0, ht1, fun a hFa => ?_⟩
  by_cases hga : 0 < g a
  · have hmem : a ∈ g.support := Finsupp.mem_support_iff.2 hga.ne'
    have := htr a hmem
    rw [if_pos ⟨hFa, hga⟩, le_div_iff₀ hga] at this
    exact this
  · have : g a ≤ 0 := not_lt.1 hga
    have h1 : t * g a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le this
    have h2 : 0 ≤ η * F a := mul_nonneg hη.le (hF a)
    linarith

end Aux

section Birational

variable {X Y Z : Scheme.{0}}

/-- The partial map given by the inclusion of a dense open `U`, composed with `q`, represents
`q`. -/
theorem toRationalMap_ι_comp {U : X.Opens} (hU : Dense (U : Set X))
    (q : X ⟶ Z) : (⟨U, hU, U.ι ≫ q⟩ : X.PartialMap Z).toRationalMap = q.toRationalMap := by
  change _ = q.toPartialMap.toRationalMap
  rw [← Scheme.PartialMap.restrict_toRationalMap q.toPartialMap U hU le_top]
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  change U.ι ≫ q = (X.isoOfEq rfl).hom ≫ (X.homOfLE (le_top : U ≤ ⊤) ≫ X.topIso.hom ≫ q)
  simp [Scheme.topIso_hom]

/-- The partial map underlying a partial isomorphism is dominant. -/
theorem isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance


/-- A representative of a composite: if `f` maps a dense open `O ⊆ dom f` into `dom g` through
`β`, then `g ∘ f` is represented on `O` by `β` followed by `g`. -/
theorem comp_toRationalMap_eq [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl



/-- Composition on the left respects equality of the first map. -/
theorem comp_eq_comp_of_eq [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} [f.IsDominant] [f'.IsDominant] (h : f = f') (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl


end Birational

end Helpers_lem_bsl_b_to_c_smooth_model
