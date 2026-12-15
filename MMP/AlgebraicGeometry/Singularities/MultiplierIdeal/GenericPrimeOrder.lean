module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IdealSheafOrder
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus

/-!
# The order of a multiplier ideal along a prime divisor of a smooth variety

Let `X` be a smooth variety, `D` an effective `ℝ`-divisor on `X` and `Γ ⊆ X` a prime divisor,
regarded as the divisor `(X, id_X, Γ)` over `X`. Some open `U ⊆ X` containing the generic point
of `Γ` meets `Γ` in a smooth divisor containing the support of `D`, so `id_U` is a log resolution
of `D|_U`. Since `K_{X/X} = 0`, the multiplier ideal `𝒥(X, D)` agrees with `𝒪_X(-⌊D⌋)` at the
generic point of `Γ`. Hence `ord_Γ(𝒥(X, D)) = ⌊coeff_Γ D⌋`.

## Main results

* `Intersection.IsMultiplierIdeal.ordIdealSheaf_self_eq_floor_coeff`:
  `ord_Γ(𝒥(X, D)) = ⌊coeff_Γ D⌋` for a prime divisor `Γ` of `X`.

## Implementation notes

* The multiplier ideal `𝒥(X, D)` is recorded, as in `Intersection.IsMultiplierIdeal`, by its
  sections over the opens of `X` as subsets of `K(X)`. The order `ord_Γ` is defined for ideal
  sheaves (`Mori.DivisorOver.ordIdealSheaf`), so the statement is about an ideal sheaf `I` of `X`
  whose ideals on the non-empty affine opens are the sections of `𝒥(X, D)`; such an `I` exists
  for effective `D` (`Intersection.IsMultiplierIdealOn.exists_idealSheafData`) and is unique.
* The coefficient `coeff_Γ D` is read off the Weil `ℝ`-divisor `wD` of the `ℝ`-Cartier divisor `D`
  (`Intersection.IsWeilRDivisorOf`).
* The divisor `(X, id_X, Γ)` over `X` is a `Flips.SmoothProperDivisorOver` with model `X` and
  morphism `𝟙 X`.
* The instance `[IsNormal X]` follows from the smoothness of `X` and is assumed only so that the
  divisor `(X, 𝟙 X, Γ)` over `X` can be written in the statement.
* Lazarsfeld works over `ℂ`; here `k` is any field.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], Chapter 9
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

open MMP.Mori (RDivisor)

/-- A point over an open where `μ` is an isomorphism is not in the exceptional locus. -/
private theorem notMem_exceptionalLocus_of_mem_preimage {X' X : Scheme.{u}} (μ : X' ⟶ X)
    (W : X.Opens) [IsIso (μ ∣_ W)] {x : X'} (hx : x ∈ μ ⁻¹ᵁ W) : x ∉ exceptionalLocus μ :=
  fun h => mem_exceptionalLocus_iff.mp h _ hx (μ.isOpenImmersion_preimage_ι_comp W)

/-- Every neighbourhood of the generic point of a prime divisor contains an affine open carrying a
section whose germ at that point is irreducible, i.e. a uniformizer. -/
public theorem exists_isAffineOpen_germ_irreducible {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (Γ : MMP.Mori.PrimeDivisor X) (O : X.Opens)
    (hO : Γ.genericPoint ∈ O) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hξU : Γ.genericPoint ∈ U), U ≤ O ∧
      ∃ t : Γ(X, U), Irreducible ((X.presheaf.germ U Γ.genericPoint hξU).hom t) := by
  have := Γ.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk Γ.genericPoint)
  obtain ⟨U₀, hξU₀, t₀, ht₀⟩ := TopCat.Presheaf.germ_exist X.presheaf ϖ
  obtain ⟨U, hU, hξU, hUle⟩ := exists_isAffineOpen_mem_and_subset
    (x := Γ.genericPoint) (U := U₀ ⊓ O) ⟨hξU₀, hO⟩
  have hUU₀ : U ≤ U₀ := fun x hx => (hUle hx).1
  refine ⟨U, hU, hξU, fun x hx => (hUle hx).2, X.presheaf.map (homOfLE hUU₀).op t₀, ?_⟩
  have ht : (X.presheaf.germ U Γ.genericPoint hξU).hom
      (X.presheaf.map (homOfLE hUU₀).op t₀) = ϖ := by
    rw [← ht₀]
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hUU₀) Γ.genericPoint hξU t₀
  rwa [ht]

/-- The condition `v_P(μ^* g) ≤ exp m` at a prime divisor `P` of `X'` lying over a prime divisor
`Q` of `X` along which `μ` is a local isomorphism reads `-m ≤ ord_Q(g)`. -/
public theorem valuationOver_le_exp_iff {X' X : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (μ : X' ⟶ X) [IsDominant μ]
    (P : MMP.Mori.PrimeDivisor X') (Q : MMP.Mori.PrimeDivisor X)
    (h : ∀ g : X.functionField,
      X'.ord (functionFieldMap μ g) P.genericPoint = X.ord g Q.genericPoint) (m : ℤ)
    {g : X.functionField} (hg : g ≠ 0) :
    P.valuationOver μ g ≤ WithZero.exp m ↔ -m ≤ X.ord g Q.genericPoint := by
  have hg' : functionFieldMap μ g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (functionFieldMap μ).injective]
  rw [MMP.Mori.PrimeDivisor.valuationOver_apply,
    MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg', h g, WithZero.exp_le_exp]
  exact neg_le

/-- **The multiplier ideal at the generic point of a prime divisor** (Lazarsfeld, Ch. 9). Let `X`
be a smooth variety over `k`, `D` an `ℝ`-divisor on `X` with effective Weil `ℝ`-divisor `wD`,
`J = 𝒥(X, D)` its multiplier ideal and `I` the ideal sheaf of `X` with sections `J`. For a prime
divisor `Γ ⊆ X`, regarded as the divisor `(X, id_X, Γ)` over `X`,
`ord_Γ(𝒥(X, D)) = ⌊coeff_Γ D⌋`. -/
@[mmp "lem_ami_multiplier_ideal_generic_prime"]
public theorem IsMultiplierIdeal.ordIdealSheaf_self_eq_floor_coeff {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsNormal X] {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    {D : RCartierDivisor X} {wD : RDivisor X} (hw : IsWeilRDivisorOf D wD)
    (hD : WeilRDivisor.IsEffective wD) {J : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX D J) {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (Γ : MMP.Mori.PrimeDivisor X) :
    (({ Y := X
        f := 𝟙 X
        isNormalVariety := ⟨by rw [Category.id_comp]; infer_instance, inferInstance⟩
        isBirationalMorphism := MMP.Mori.isBirationalMorphism_of_isIso (𝟙 X)
        E := Γ
        isProper := inferInstance
        isSmoothVariety := by rw [Category.id_comp]; infer_instance } :
        MMP.Flips.SmoothProperDivisorOver k sX).toDivisorOver.ordIdealSheaf I) =
      ((⌊wD.coeff Γ⌋ : ℤ) : WithTop ℤ) := by
  classical
  haveI : MMP.Mori.IsVariety k sX := inferInstance
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  unfold MMP.Mori.DivisorOver.ordIdealSheaf
  obtain ⟨X', μ, hlog, hint, hnoe, hnor, hdom, K, wK, F, hK, hwK, hF, hJeq⟩ := hJ
  obtain ⟨hproj, hbir, hvar, hsm, -⟩ := hlog
  haveI : IsProper μ := isProper_of_isProjectiveMorphism μ hproj
  have hξ := MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal μ hbir
    Γ.coheight_genericPoint.le
  haveI : IsIso (μ ∣_ MMP.Mori.biregularLocus μ) := MMP.Mori.isBiregular_biregularLocus μ
  obtain ⟨Γ', hΓ'W, hΓ'μ⟩ := μ.exists_primeDivisor_genericPoint_of_isIso_morphismRestrict
    (MMP.Mori.biregularLocus μ) Γ hξ
  have key : ∀ (P : MMP.Mori.PrimeDivisor X') (Q : MMP.Mori.PrimeDivisor X),
      P.genericPoint ∈ μ ⁻¹ᵁ MMP.Mori.biregularLocus μ → Q.genericPoint = μ P.genericPoint →
      wK.coeff P = 0 ∧ F.coeff P = wD.coeff Q ∧
        ∀ g : X.functionField, X'.ord (functionFieldMap μ g) P.genericPoint =
          X.ord g Q.genericPoint := by
    intro P Q hP hQ
    have := μ.isIso_stalkMap_of_mem_preimage _ hP
    refine ⟨?_, hF.coeff_eq_of_genericPoint_eq hw hQ, fun g =>
      μ.ord_functionFieldMap_of_isIso_stalkMap P Q hQ g⟩
    by_contra h
    refine notMem_exceptionalLocus_of_mem_preimage μ _ hP ?_
    exact hK.support_subset_exceptionalLocus sX hsm hbir hwK h
      (by rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl)
  have hcond : ∀ (P : MMP.Mori.PrimeDivisor X') (Q : MMP.Mori.PrimeDivisor X),
      P.genericPoint ∈ μ ⁻¹ᵁ MMP.Mori.biregularLocus μ → Q.genericPoint = μ P.genericPoint →
      ∀ g : X.functionField, g ≠ 0 →
        (P.valuationOver μ g ≤ WithZero.exp ((wK - WeilRDivisor.roundDown F).coeff P) ↔
          ⌊wD.coeff Q⌋ ≤ X.ord g Q.genericPoint) := by
    intro P Q hP hQ g hg
    obtain ⟨h1, h2, h3⟩ := key P Q hP hQ
    rw [MMP.Mori.DivisorWithCoeffs.coeff_sub, h1, WeilRDivisor.coeff_roundDown, h2,
      valuationOver_le_exp_iff μ P Q h3 _ hg]
    simp
  have hA : ∀ s ∈ IdealSheafData.stalk I Γ.genericPoint,
      algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s = 0 ∨
        ⌊wD.coeff Γ⌋ ≤ X.ord (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s)
          Γ.genericPoint := by
    intro s hs
    by_cases hs0 : algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s = 0
    · exact Or.inl hs0
    right
    obtain ⟨U₁, hU₁, hξU₁, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := Γ.genericPoint) (U := ⊤) trivial
    obtain ⟨f, u, hf, hu, hsu⟩ := IdealSheafData.exists_mul_germ_eq_of_mem_stalk I ⟨U₁, hU₁⟩ hξU₁ hs
    haveI : Nonempty U₁ := ⟨⟨Γ.genericPoint, hξU₁⟩⟩
    have hJf : X.germToFunctionField U₁ f ∈ J U₁ := by
      rw [hI ⟨U₁, hU₁⟩]
      exact ⟨f, hf, rfl⟩
    rw [hJeq] at hJf
    have hΓ'U : (Γ'.support ∩ μ ⁻¹ᵁ U₁).Nonempty := by
      refine ⟨Γ'.genericPoint, ?_, ?_⟩
      · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
      · show μ Γ'.genericPoint ∈ U₁
        rw [hΓ'μ]
        exact hξU₁
    have h1 := hJf.2 Γ' hΓ'U
    have hgf : X.germToFunctionField U₁ f =
        algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s *
          algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField
            ((X.presheaf.germ U₁ Γ.genericPoint hξU₁).hom u) := by
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hξU₁ f, ← hsu, map_mul]
    have hu0 : algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField
        ((X.presheaf.germ U₁ Γ.genericPoint hξU₁).hom u) ≠ 0 :=
      (hu.map (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField)).ne_zero
    have hgf0 : X.germToFunctionField U₁ f ≠ 0 := by
      rw [hgf]
      exact mul_ne_zero hs0 hu0
    have h2 := (hcond Γ' Γ hΓ'W hΓ'μ.symm _ hgf0).mp h1
    rwa [hgf, Scheme.ord_mul hs0 hu0, Γ.ord_algebraMap_of_isUnit hu, add_zero] at h2
  have hB : ∃ s ∈ IdealSheafData.stalk I Γ.genericPoint,
      algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s ≠ 0 ∧
        X.ord (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s) Γ.genericPoint =
          ⌊wD.coeff Γ⌋ := by
    have hn : 0 ≤ ⌊wD.coeff Γ⌋ := Int.floor_nonneg.mpr (hD Γ)
    have := Γ.isDiscreteValuationRing_localRing
    let C : Set X := ⋃ Q ∈ (wD.support.filter (· ≠ Γ)), (Q.support : Set X)
    have hCc : IsClosed C := (Finset.finite_toSet _).isClosed_biUnion fun Q _ => by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isClosed_closure
    have hξC : Γ.genericPoint ∉ C := by
      simp only [C, Set.mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
      intro Q hQ hξQ
      exact hQ.2 (primeDivisor_eq_of_genericPoint_mem_support hξQ)
    let O : X.Opens := ⟨Cᶜ, hCc.isOpen_compl⟩ ⊓ MMP.Mori.biregularLocus μ
    have hξO : Γ.genericPoint ∈ O := ⟨hξC, hξ⟩
    obtain ⟨U, hU, hξU, hUO', t, hϖ⟩ := exists_isAffineOpen_germ_irreducible Γ O hξO
    have hUO : ∀ x ∈ U, x ∈ O := fun _ hx => hUO' hx
    obtain ⟨ϖ, ht⟩ : ∃ ϖ, (X.presheaf.germ U Γ.genericPoint hξU).hom t = ϖ := ⟨_, rfl⟩
    rw [ht] at hϖ
    haveI : Nonempty U := ⟨⟨Γ.genericPoint, hξU⟩⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = ⌊wD.coeff Γ⌋ := ⟨_, Int.toNat_of_nonneg hn⟩
    have hϖ0 : algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk Γ.genericPoint)
        X.functionField)).mpr hϖ.ne_zero
    have htf : X.germToFunctionField U t =
        algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField ϖ := by
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hξU t, ht]
    have htf0 : X.germToFunctionField U t ≠ 0 := htf ▸ hϖ0
    have ht0 : t ≠ 0 := fun h => htf0 (by rw [h, map_zero])
    obtain ⟨g, hgdef⟩ : ∃ g : X.functionField, g = (X.germToFunctionField U t) ^ m := ⟨_, rfl⟩
    have hg0 : g ≠ 0 := by rw [hgdef]; exact pow_ne_zero _ htf0
    have hordg : X.ord g Γ.genericPoint = ⌊wD.coeff Γ⌋ := by
      rw [hgdef, Scheme.ord_pow htf0, htf, Γ.ord_algebraMap_of_irreducible hϖ, hm, mul_one]
    have hordt : ∀ x ∈ U, 0 ≤ X.ord (X.germToFunctionField U t) x := by
      intro x hx
      have h := Scheme.ord_le_smul (X := X) (U := U) hx ht0 (1 : X.functionField)
      rwa [Scheme.ord_one, show t • (1 : X.functionField) = X.germToFunctionField U t by
        simp [Algebra.smul_def]; rfl] at h
    have hgJ : g ∈ multiplierIdealSections μ (wK - WeilRDivisor.roundDown F) U := by
      refine ⟨fun h => ?_, fun P hP => ?_⟩
      · exfalso
        have h' : Γ'.genericPoint ∈ μ ⁻¹ᵁ U := by
          show μ Γ'.genericPoint ∈ U
          rw [hΓ'μ]
          exact hξU
        rw [h] at h'
        exact h'
      · obtain ⟨y, hyP, hyU⟩ := hP
        have hηU : P.genericPoint ∈ μ ⁻¹ᵁ U := by
          have hsp : P.genericPoint ⤳ y := by
            rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
            exact hyP
          exact hsp.mem_open (μ ⁻¹ᵁ U).isOpen hyU
        have hηW : P.genericPoint ∈ μ ⁻¹ᵁ MMP.Mori.biregularLocus μ := (hUO _ hηU).2
        have hnot : ¬ P.support ⊆ exceptionalLocus μ := fun h =>
          notMem_exceptionalLocus_of_mem_preimage μ _ hηW
            (h (by rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
                   exact subset_closure rfl))
        obtain ⟨Q, hQ, -⟩ := exists_primeDivisor_genericPoint_eq_of_not_subset hnot
        rw [hcond P Q hηW hQ g hg0]
        have hQU : Q.genericPoint ∈ U := by
          rw [hQ]
          exact hηU
        by_cases hQΓ : Q = Γ
        · rw [hQΓ]
          exact hordg.ge
        · have hc : wD.coeff Q = 0 := by
            by_contra hne
            have hmem : Q ∈ wD.support.filter (· ≠ Γ) :=
              Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hQΓ⟩
            have hQC : Q.genericPoint ∈ C := Set.mem_biUnion hmem (by
              rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
              exact subset_closure rfl)
            exact (hUO _ hQU).1 hQC
          rw [hc, Int.floor_zero, hgdef, Scheme.ord_pow htf0]
          exact mul_nonneg (Nat.cast_nonneg _) (hordt _ hQU)
    have hmem : g ∈ J (⟨U, hU⟩ : X.affineOpens) := by
      rw [hJeq]
      exact hgJ
    rw [hI ⟨U, hU⟩] at hmem
    obtain ⟨f, hf, hfg⟩ := hmem
    refine ⟨(X.presheaf.germ U Γ.genericPoint hξU).hom f, ?_, ?_, ?_⟩
    · rw [IdealSheafData.stalk_eq_map_germ I Γ.genericPoint ⟨U, hU⟩ hξU]
      exact Ideal.mem_map_of_mem _ hf
    · rw [Scheme.algebraMap_germ_eq_germToFunctionField X hξU f]
      exact hfg ▸ hg0
    · rw [Scheme.algebraMap_germ_eq_germToFunctionField X hξU f]
      exact hfg ▸ hordg
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ fun w hw => ?_
  · rintro ⟨s, hs⟩
    show _ ≤ MMP.Mori.DivisorOver.orderFunction _
      (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s)
    by_cases h0 : algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s = 0
    · simp [MMP.Mori.DivisorOver.orderFunction, h0]
    · simp [MMP.Mori.DivisorOver.orderFunction, h0, (hA s hs).resolve_left h0]
  · obtain ⟨s, hs, hs0, hso⟩ := hB
    refine ⟨⟨s, hs⟩, lt_of_le_of_lt ?_ hw⟩
    show MMP.Mori.DivisorOver.orderFunction _
      (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField s) ≤ _
    simp [MMP.Mori.DivisorOver.orderFunction, hs0, hso]

end MMP.Intersection
