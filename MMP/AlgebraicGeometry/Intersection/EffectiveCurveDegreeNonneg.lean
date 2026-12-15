module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
public import MMP.AlgebraicGeometry.Divisor.CartierMovingLemma
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso

/-!
# An effective Cartier divisor meets a curve outside its support non-negatively

Let `X` be a normal proper scheme over a field `k`, `Γ` an effective Cartier divisor on `X` and
`Z ⊆ X` an integral closed subscheme of dimension at most one (an integral curve) which is not
contained in the support `Supp Γ`. Then the intersection number `(Γ · Z)` is non-negative: the
section `1` of `𝒪_X(Γ)` restricts to a section of `𝒪_X(Γ)|_Z` not vanishing at the generic point
of `Z`, whose zero scheme is an effective Cartier divisor `D_Z` of `Z` of dimension `≤ 0`, and
`(Γ · Z) = χ(D_Z, 𝒪_{D_Z}) = h⁰(D_Z, 𝒪_{D_Z}) ≥ 0`.

## Main results

* `Mori.Divisor.intersectionNumberOn_nonneg_of_isEffective`: `0 ≤ (Γ · Z)`.

## Implementation notes

[KollarMori] assume `X` is a normal projective variety; here `X` is only assumed normal, locally
Noetherian and proper over `k`, the hypotheses under which `Mori.Divisor.intersectionNumberOn` is
defined. The divisor `Γ` is a Weil divisor which is Cartier (`Mori.Divisor.IsCartier`) and
effective, and the curve is a closed immersion `i : Z ⟶ X` from an integral scheme with
`dim Z ≤ 1`; the condition `Z ⊄ Supp Γ` says that the image of `i` is not contained in `Supp Γ`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.34
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

section Helpers

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The section `1` of `𝒪_X(D)` over `⊤`, for an effective `D`. -/
private noncomputable def oneSection {D : Divisor X} (h : 0 ≤ D) : Γ(D.divisorialSheaf, ⊤) :=
  ⟨1, IsDivisorialSection.one h ⊤⟩

private theorem oneSection_smul_val {D : Divisor X} (h : 0 ≤ D) (W : X.Opens) (c : Γ(X, W)) :
    ((c • (D.divisorialSheaf.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (oneSection h) :
      Γ(D.divisorialSheaf, W)) : Γ(D.divisorialSheaf, W)).1 =
      (toRationalFunctionsPresheaf X).app (Opposite.op W) c := by
  funext Z
  change X.presheaf.germ W _ Z.2 c * 1 = _
  rw [mul_one]
  rfl

/-- On an open away from the support of `D`, the section `1` generates `𝒪_X(D)`. -/
private theorem bijective_smul_oneSection {D : Divisor X} (h : 0 ≤ D) {W : X.Opens}
    (hW : W ≤ MMP.Flips.divisorSuppCompl D) :
    Function.Bijective fun c : Γ(X, W) =>
      c • (D.divisorialSheaf.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (oneSection h) := by
  refine ⟨fun c c' hcc => ?_, fun φ => ?_⟩
  · apply toRationalFunctionsPresheaf_app_injective W
    rw [← oneSection_smul_val h W c, ← oneSection_smul_val h W c']
    exact congrArg Subtype.val hcc
  · have hφ : (0 : Divisor X).IsDivisorialSection W φ.1 := by
      intro E hE
      have := φ.2 E hE
      rw [MMP.Flips.coeff_eq_zero_of_le_divisorSuppCompl hW hE] at this
      rw [DivisorWithCoeffs.coeff_zero]
      exact this
    obtain ⟨s, hs⟩ := IsDivisorialSection.exists_eq hφ
    refine ⟨s, Subtype.ext ?_⟩
    rw [oneSection_smul_val h W s]
    exact hs

/-- The section `1` of `𝒪_X(D)` does not vanish at the points off the support of `D`. -/
private theorem mem_nvOpen_oneSection [CompactSpace X] {D : Divisor X} (hD : D.IsCartier)
    (h : 0 ≤ D) {x : X} (hx : x ∈ MMP.Flips.divisorSuppCompl D) :
    haveI := hD.isInvertibleModule_divisorialSheaf
    x ∈ Stacks.ProjectiveFromSections.nvOpen D.divisorialSheaf (oneSection h) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  rw [Stacks.ProjectiveFromSections.nvOpen, Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff]
  have := Scheme.Modules.germ_notMem_maximalSmul_of_bijective_smul D.divisorialSheaf
    ((D.divisorialSheaf.presheaf.map (homOfLE (le_top : MMP.Flips.divisorSuppCompl D ≤ ⊤)).op).hom
      (oneSection h)) (fun W hW => by
        have := bijective_smul_oneSection h hW
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact this) x hx
  erw [TopCat.Presheaf.germ_res_apply] at this
  exact this

end Helpers

/-- The Euler characteristic of a coherent module on a proper scheme of dimension at most `0`
over a field is non-negative: it is `h⁰`, the higher cohomology vanishing. -/
private theorem eulerCharacteristic_nonneg_of_dim_le_zero {k : Type u} [Field k] {D : Scheme.{u}}
    (g : D ⟶ Spec (.of k)) [IsProper g] (hD : topologicalKrullDim D ≤ ((0 : ℕ) : WithBot ℕ∞))
    (F : D.Modules) (hF : F.IsCoherent) : 0 ≤ @eulerCharacteristic k _ D g _ F hF := by
  haveI := hF
  rw [eulerCharacteristic_eq_finsum]
  have hsupp : topologicalKrullDim (SheafOfModules.supp F) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le D _).trans hD
  have hz : ∀ n : ℕ, n ≠ 0 → Module.finrank k (cohomologyOverField k g F n) = 0 := by
    intro n hn
    obtain ⟨-, hv⟩ := MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper k g F
    have h := hv n (lt_of_le_of_lt hsupp (by exact_mod_cast Nat.pos_of_ne_zero hn))
    haveI := ModuleCat.isZero_iff_subsingleton.mp h
    exact Module.finrank_zero_of_subsingleton
  rw [finsum_eq_single _ 0 (fun n hn => by simp [hz n hn])]
  simp

/-- **An effective Cartier divisor meets a curve outside its support non-negatively.** Let `X` be
a normal locally Noetherian scheme, proper over a field `k`, `Γ` an effective Cartier divisor on
`X` and `i : Z ⟶ X` an integral closed subscheme of dimension at most one whose image is not
contained in `Supp Γ`. Then `0 ≤ (Γ · Z)`. -/
@[mmp "lem_nud_curve_degree_effective"]
public theorem intersectionNumberOn_nonneg_of_isEffective (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsLocallyNoetherian X] [IsNormal X]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] (hd : topologicalKrullDim Z ≤ (1 : ℕ))
    {Γ : Divisor X} (hΓ : Γ.IsCartier) (hΓe : Γ.IsEffective)
    (hZ : ¬Set.range i.base ⊆ (Γ.supp : Set X)) :
    0 ≤ intersectionNumberOn k f i 1 hd (fun _ => Γ) fun _ => hΓ := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI hM := hΓ.isInvertibleModule_divisorialSheaf
  have h0 : 0 ≤ Γ := DivisorWithCoeffs.isEffective_iff_nonneg.mp hΓe
  haveI hN : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback i).obj Γ.divisorialSheaf) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i _
  have hη : i (genericPoint Z) ∈ MMP.Flips.divisorSuppCompl Γ := by
    show i.base (genericPoint Z) ∉ (Γ.supp : Set X)
    intro hmem
    apply hZ
    rintro _ ⟨z, rfl⟩
    exact ((genericPoint_specializes z).map i.base.hom.continuous).mem_closed Γ.isClosed_supp hmem
  have hξ : genericPoint Z ∈ Stacks.ProjectiveFromSections.nvOpen
      ((Scheme.Modules.pullback i).obj Γ.divisorialSheaf)
      ((pullbackGlobalSections i Γ.divisorialSheaf).hom (oneSection h0)) := by
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections]
    exact mem_nvOpen_oneSection hΓ h0 hη
  obtain ⟨D, hD, ⟨e⟩, -⟩ := MMP.Fourfold.exists_isEffective_nonempty_sheaf_iso_of_mem_nvOpen _ _ hξ
  have hd' : topologicalKrullDim Z ≤ ((0 + 1 : ℕ) : WithBot ℕ∞) := hd
  have key := MMP.Mori.sheafIntersectionNumber_eq_of_isEffective k f i 0 hd'
    (fun _ => Γ.divisorialSheaf) D hD e.symm
  have hdim := MMP.Mori.topologicalKrullDim_subscheme_le_of_isEffective k f i 0 hd' D hD
  unfold intersectionNumberOn
  rw [key]
  refine Finset.sum_nonneg fun I _ => ?_
  obtain rfl := Finset.eq_empty_of_isEmpty I
  simp only [Finset.card_empty, pow_zero, one_mul]
  exact eulerCharacteristic_nonneg_of_dim_le_zero _ hdim _ _

end MMP.Mori.Divisor
