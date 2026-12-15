module

public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Relative Picard number one, discrepancies and strict transforms

This file collects facts used to compare a contraction `f : X ⟶ Z` of relative Picard number one
with a flip of it.

If `ρ(X/Z) = 1`, the space `N¹(X/Z)` of numerical classes of `ℝ`-Cartier divisors modulo those
which are numerically `f`-trivial is a line. Hence once `δ` has nonzero degree on one contracted
curve, every `ℝ`-Cartier divisor `M` is numerically proportional to `δ` over `Z`:
`M · C = c (δ · C)` for one `c` and every curve `C` contracted by `f`. A positive combination of
`f`-ample Cartier divisors has positive degree on every curve contracted by `f`, and a numerically
`f`-trivial divisor has degree zero there.

A discrepancy `a(F, X, D')` of a divisor `F` over `X` for one boundary `D'` yields a discrepancy
`a(F, X, D)` for every `D` with `K_X + D` `ℝ`-Cartier.

Changing the coefficients of a divisor commutes with the strict transform `(f⁺)⁻¹_* f_*` of a flip,
an `f`-ample `ℝ`-divisor is `ℝ`-Cartier, and a rational map `X₁ ⤏ X₂` into a proper birational
model `X₂ ⟶ S` is determined by its composite to `S`.

## Main results

* `MMP.Flips.exists_intersectionNumber_eq_mul_of_relativePicardNumber_eq_one_of_ne_zero`: if
  `ρ(X/Z) = 1`, intersection numbers of `ℝ`-Cartier divisors with contracted curves are
  proportional.
* `MMP.Flips.sum_mul_degreeOn_pos_of_isContractedBy`: a positive combination of `f`-ample Cartier
  divisors is positive on curves contracted by `f`.
* `MMP.Flips.IsNumericallyTrivialOver.eq_zero_of_isRIntersectionNumber`: a numerically
  `f`-trivial divisor is zero on curves contracted by `f`.
* `MMP.Flips.IsDiscrepancy.exists_isDiscrepancy_of_isCartierCombination`: discrepancies exist for
  every boundary with `ℝ`-Cartier log canonical divisor.
* `MMP.Mori.Divisor.toQDivisor_flipTransform`, `MMP.Mori.QDivisor.toRDivisor_flipTransform`: the
  strict transform commutes with changing coefficients from `ℤ` to `ℚ` and from `ℚ` to `ℝ`.
* `MMP.Mori.IsBirationalMorphism.rationalMap_eq_of_compHom_eq`: rational maps into a proper
  birational model of a base are unique.

## Implementation notes

The uniqueness of rational maps is stated for schemes in `Scheme.{0}`, the universe of the
comparison of morphisms through a proper birational morphism on which it rests,
`MMP.Fourfold.TerminalChainComparison.Main.eq_of_comp_eq`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section RelativePicardNumberOne

variable {k : Type u} [Field k] {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z}

/-- If `ρ(X/Z) = 1` and `δ` has nonzero degree on some curve contracted by `f`, then every
`ℝ`-Cartier divisor `M` is numerically proportional to `δ` over `Z`: there is `c` with
`M · C = c (δ · C)` for every proper curve `C` contracted by `f`. This holds because
`N¹(X/Z)` is a line, spanned by the class of `δ`. -/
theorem exists_intersectionNumber_eq_mul_of_relativePicardNumber_eq_one_of_ne_zero
    (hρ : relativePicardNumber sX f = 1) {δ : KCartierDivisor ℝ X} {C₀ : ProperCurve sX}
    (hC₀ : C₀.IsContractedBy f) (hδ : (C₀.cycle ℝ).intersectionNumber δ ≠ 0)
    (M : KCartierDivisor ℝ X) :
    ∃ c : ℝ, ∀ C : ProperCurve sX, C.IsContractedBy f →
      (C.cycle ℝ).intersectionNumber M = c * (C.cycle ℝ).intersectionNumber δ := by
  have hv : (Submodule.Quotient.mk δ : RelativeNumericalDivisorClasses sX f) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors]
    exact fun h => hδ (h C₀ hC₀)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp
    (Module.finrank_eq_of_rank_eq (by rw [Cardinal.toENat_eq_one.mp hρ]; rfl))
    (Submodule.Quotient.mk M)
  refine ⟨c, fun C hC => ?_⟩
  have h1 : M - c • δ ∈ relativeNumericallyTrivialDivisors sX f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  have h := (mem_relativeNumericallyTrivialDivisors sX f).mp h1 C hC
  simp only [OneCycle.intersectionNumber, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h ⊢
  linarith

end RelativePicardNumberOne

section Degrees

variable {k : Type u} [Field k] {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z}
  [IsLocallyNoetherian X] [IsNormal X]

/-- For a Cartier divisor `D` there is a Cartier divisor `E : X.CartierDivisor` whose intersection
number with every proper curve `C` is the degree of `𝒪_X(D)` on `C`. -/
theorem exists_intersectionNumber_ofCartier_eq_degreeOn [CompactSpace X] [IsIntegral X]
    (D : Divisor X) (hD : D.IsCartier) :
    ∃ E : X.CartierDivisor, ∀ C : ProperCurve sX,
      (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        (D.degreeOn k sX C.ι C.dim_le hD : ℝ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf
  refine ⟨E, fun C => ?_⟩
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sX C.ι C.dim_le e).symm

/-- A positive combination `∑ⱼ rⱼ Aⱼ` of `f`-ample Cartier divisors has positive degree on every
proper curve contracted by `f`. -/
theorem sum_mul_degreeOn_pos_of_isContractedBy [CompactSpace X] {m : ℕ} (hm : 1 ≤ m)
    {r : Fin m → ℝ} (hr : ∀ j, 0 < r j) {A : Fin m → Divisor X}
    (hAc : ∀ j, (A j).IsCartier) (hA : ∀ j, IsRelativelyAmpleCartier f (A j))
    (C : ProperCurve sX) (hC : C.IsContractedBy f) :
    0 < ∑ j, r j * ((A j).degreeOn k sX C.ι C.dim_le (hAc j) : ℝ) := by
  refine Finset.sum_pos (fun j _ => mul_pos (hr j) ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  haveI := (hAc j).isInvertibleModule_divisorialSheaf
  have hamp : MMP.Mori.IsRelativelyAmple f (A j).divisorialSheaf := fun y => by
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
    exact ⟨V, hV, hyV, (hA j).2 V hV⟩
  exact_mod_cast
    MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy f _ hamp C hC

/-- A numerically `f`-trivial `ℝ`-divisor has intersection number `0`, computed by any
presentation, with every proper curve contracted by `f`. -/
theorem IsNumericallyTrivialOver.eq_zero_of_isRIntersectionNumber [QuasiCompact sX]
    {N : RDivisor X} (hN : IsNumericallyTrivialOver k sX f N) {C : ProperCurve sX}
    (hC : C.IsContractedBy f) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber k sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero C)

/-- An `f`-ample `ℝ`-divisor is `ℝ`-Cartier. -/
theorem IsRelativelyAmple.isCartierCombination [CompactSpace X] {A : RDivisor X}
    (hA : IsRelativelyAmple f A) : IsCartierCombination A := by
  obtain ⟨m, r, L, -, -, hL, rfl⟩ := hA
  exact isCartierCombination_sum_smul_toRDivisor _ _ _ fun j _ => (hL j).1

end Degrees

section Discrepancy

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` with a proper
model has a discrepancy computed with these choices. -/
private theorem exists_isDiscrepancyWith_of_presentation (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- A discrepancy of `F` for one boundary `D'` yields a discrepancy of `F` for every boundary `D`
with `K_X + D` `ℝ`-Cartier. -/
theorem IsDiscrepancy.exists_isDiscrepancy_of_isCartierCombination {n : ℕ} {K : Divisor X}
    {D D' : RDivisor X} {F : Valuation X.functionField (WithZero (Multiplicative ℤ))} {a' : ℝ}
    (h' : IsDiscrepancy sX n K D' F a')
    (hC : IsCartierCombination (Divisor.toRDivisor K + D)) :
    ∃ a, IsDiscrepancy sX n K D F a := by
  obtain ⟨hK, -, hF, E, ω, m, r, L, hE, hω, hwd⟩ := h'
  obtain ⟨hX, hn, hω0, -⟩ := id hwd
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hC
  rw [← hω] at hsum₂
  obtain ⟨a, ha⟩ := exists_isDiscrepancyWith_of_presentation hX hn hω0 hLc₂ hsum₂ E
  exact ⟨a, hK, hC, hF, E, ω, m₂, r₂, L₂, hE, hω, ha⟩

end Discrepancy

end MMP.Flips

namespace MMP.Mori

section Transform

variable {X Y X' : Scheme.{u}}

/-- Pushing prime divisors forward commutes with changing coefficients. -/
private theorem DivisorWithCoeffs.mapPrimeDivisors_mapCoeffsAddMonoidHom {R S : Type*}
    [AddCommMonoid R] [AddCommMonoid S] (φ : PrimeDivisor X → Option (PrimeDivisor Y))
    (g : R →+ S) (D : DivisorWithCoeffs R X) :
    mapPrimeDivisors φ (mapCoeffsAddMonoidHom g D) =
      mapCoeffsAddMonoidHom g (mapPrimeDivisors φ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single E r =>
    simp only [mapCoeffsAddMonoidHom, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_single, mapPrimeDivisors_single]
    cases φ E <;> simp [Finsupp.mapRange_single]

/-- The strict transform `(f⁺)⁻¹_* f_*` commutes with changing coefficients. -/
private theorem flipTransform_mapCoeffsAddMonoidHom {R S : Type*} [AddCommMonoid R]
    [AddCommMonoid S]
    (f : X ⟶ Y) (fp : X' ⟶ Y) (g : R →+ S) (D : DivisorWithCoeffs R X) :
    flipTransform f fp (DivisorWithCoeffs.mapCoeffsAddMonoidHom g D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom g (flipTransform f fp D) := by
  simp only [flipTransform, AddMonoidHom.comp_apply, inverseTransformDivisor,
    RationalMap.transformDivisor, DivisorWithCoeffs.mapPrimeDivisors_mapCoeffsAddMonoidHom]

/-- Regarding a divisor as a `ℚ`-divisor commutes with the strict transform. -/
theorem Divisor.toQDivisor_flipTransform (f : X ⟶ Y) (fp : X' ⟶ Y) (D : Divisor X) :
    Divisor.toQDivisor (flipTransform f fp D) = flipTransform f fp (Divisor.toQDivisor D) :=
  (flipTransform_mapCoeffsAddMonoidHom f fp _ D).symm

/-- Regarding a `ℚ`-divisor as an `ℝ`-divisor commutes with the strict transform. -/
theorem QDivisor.toRDivisor_flipTransform (f : X ⟶ Y) (fp : X' ⟶ Y) (D : QDivisor X) :
    QDivisor.toRDivisor (flipTransform f fp D) = flipTransform f fp (QDivisor.toRDivisor D) :=
  (flipTransform_mapCoeffsAddMonoidHom f fp _ D).symm

end Transform

/-- **Rational maps into a proper birational model of a base are unique.** Let `π₂ : X₂ ⟶ S` be
a proper birational morphism to a normal integral scheme and `π₁ : X₁ ⟶ S` dominant. Two rational
maps `φ, φ' : X₁ ⤏ X₂` with `π₂ ∘ φ = π₁ = π₂ ∘ φ'` are equal. -/
theorem IsBirationalMorphism.rationalMap_eq_of_compHom_eq {X₁ X₂ S : Scheme.{0}} [IsIntegral X₁]
    [IsIntegral X₂] [IsIntegral S] [IsNormal S] [IsLocallyNoetherian S] {π₂ : X₂ ⟶ S}
    [IsProper π₂] (hπ₂ : IsBirationalMorphism π₂) {π₁ : X₁ ⟶ S} [IsDominant π₁]
    {φ φ' : X₁.RationalMap X₂} (h : φ.compHom π₂ = π₁.toRationalMap)
    (h' : φ'.compHom π₂ = π₁.toRationalMap) : φ = φ' := by
  obtain ⟨g, rfl⟩ := φ.exists_rep
  obtain ⟨g', rfl⟩ := φ'.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at h h'
  obtain ⟨U, hU, hUl, _, hUe⟩ := h
  obtain ⟨U', hU', hU'l, _, hU'e⟩ := h'
  have hUl' : U ≤ g.domain := hUl
  have hU'l' : U' ≤ g'.domain := hU'l
  have hUe' : X₁.homOfLE hUl' ≫ g.hom ≫ π₂ = U.ι ≫ π₁ := by
    change X₁.homOfLE hUl' ≫ g.hom ≫ π₂ =
      X₁.homOfLE (le_top : U ≤ ⊤) ≫ X₁.topIso.hom ≫ π₁ at hUe
    rw [hUe, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have hU'e' : X₁.homOfLE hU'l' ≫ g'.hom ≫ π₂ = U'.ι ≫ π₁ := by
    change X₁.homOfLE hU'l' ≫ g'.hom ≫ π₂ =
      X₁.homOfLE (le_top : U' ≤ ⊤) ≫ X₁.topIso.hom ≫ π₁ at hU'e
    rw [hU'e, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  have hd : Dense ((U ⊓ U' : X₁.Opens) : Set X₁) := by
    simpa using hU.inter_of_isOpen_left hU' U.isOpen
  have hl : U ⊓ U' ≤ g.domain := inf_le_left.trans hUl'
  have hr : U ⊓ U' ≤ g'.domain := inf_le_right.trans hU'l'
  refine ⟨U ⊓ U', hd, hl, hr, ?_⟩
  haveI : Nonempty (U ⊓ U' : X₁.Opens) := hd.nonempty.to_subtype
  have e₁ : X₁.homOfLE hl ≫ g.hom ≫ π₂ = (U ⊓ U').ι ≫ π₁ := by
    rw [← X₁.homOfLE_homOfLE (inf_le_left : U ⊓ U' ≤ U) hUl', Category.assoc, hUe',
      X₁.homOfLE_ι_assoc]
  have e₂ : X₁.homOfLE hr ≫ g'.hom ≫ π₂ = (U ⊓ U').ι ≫ π₁ := by
    rw [← X₁.homOfLE_homOfLE (inf_le_right : U ⊓ U' ≤ U') hU'l', Category.assoc, hU'e',
      X₁.homOfLE_ι_assoc]
  haveI : IsDominant (U ⊓ U').ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hd⟩
  haveI : IsDominant ((X₁.homOfLE hl ≫ g.hom) ≫ π₂) := by
    rw [Category.assoc, e₁]; infer_instance
  have key : X₁.homOfLE hl ≫ g.hom = X₁.homOfLE hr ≫ g'.hom :=
    MMP.Fourfold.TerminalChainComparison.Main.eq_of_comp_eq hπ₂ (by rw [Category.assoc, Category.assoc, e₁, e₂])
  exact key

end MMP.Mori

/-- Deprecated: use `MMP.Flips.IsRelativelyAmple.smul`. -/
@[deprecated MMP.Flips.IsRelativelyAmple.smul (since := "2026-11-28")]
theorem MMP.PlFlipOfPlFlippingContraction.isRelativelyAmple_smul' {Y Z : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z} {A : MMP.Mori.RDivisor Y}
    (hA : MMP.Flips.IsRelativelyAmple g A) {a : ℝ} (ha : 0 < a) :
    MMP.Flips.IsRelativelyAmple g (a • A) :=
  hA.smul ha
