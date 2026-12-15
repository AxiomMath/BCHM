module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.IitakaFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.SectionsAddExceptional
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints

/-!
# Horizontal sections of an Iitaka fibration have rank at most one

Let `L` be a divisor on a normal variety `X` over a field `k`, and let `(m₀, X', μ, Y, f, A, u)` be
an Iitaka fibration of `L` (`Mori.Divisor.IsIitakaFibration`): `m₀` is a positive integer with
`m₀L` Cartier, `μ : X' → X` is birational, `f : X' → Y` is a contraction, `A` is an ample Cartier
divisor on `Y`, and `u` is a rational function on `X'` with `μ^*(m₀L) - f^*A - div(u) ≥ 0`. Let
`E' ≥ 0` be a `ℚ`-divisor on `X'` with `μ_*E' = 0`, and `L' = μ^*L + E'`. Then for every integer
`i ≥ 1` the space `V(f, iL')` of horizontal sections of `iL'` (`Flips.horizontalSections`), a
vector space over the function field `k(Y)` of `Y` through `f^*`, has dimension at most one.

Two nonzero horizontal sections `ψ₁, ψ₂` have poles only along vertical prime divisors. These lie
over a proper closed subset `T` of `Y`, and twisting by a power of a section `σ` of a multiple of
`A` vanishing on `T`, and by a power of `u`, turns `ψ₁, ψ₂` into global sections `φ₁, φ₂` of a
multiple of `L`, with `ψ₁ / ψ₂ = φ₁ / φ₂`. This ratio lies in `f^* k(Y)`, since an Iitaka fibration
pulls back every ratio of sections of multiples of `L` from `k(Y)`
(`Mori.Divisor.IsIitakaFibration.functionFieldMap_mem_range`).

## Main results

* `Mori.Divisor.IsIitakaFibration.rank_horizontalSections_le_one`: `V(f, iL')` has rank at most one
  over `k(Y)` for every `i ≥ 1`.

## Implementation notes

* Fujino and Mori [FujinoMori2000] take `X` smooth projective; here `X` is a normal variety over
  any field `k`, which is what comparing sections on `X` and `X'` needs.
* The pull-back `μ^*L` is a `ℚ`-divisor `M` with `Mori.QDivisor.IsPullback` for `L` regarded as a
  `ℚ`-divisor; `L` is `ℚ`-Cartier as `m₀L` is Cartier. The divisor `E'`, integral for Fujino and
  Mori, may have rational coefficients here, and `μ_*` is the birational transform
  `Mori.RationalMap.transformDivisor` along `μ`.
* The dimension is the rank `Module.rank` over `k(Y)`, acting on `k(X')` through `f^*`, of the
  subspace `Flips.horizontalSections f (i • (M + E'))`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor

open MMP.Flips

/-- `𝒪_Y(mA) ≅ 𝒪_Y(A)^{⊗ m}` for a Cartier divisor `A`. -/
private noncomputable def divisorialSheafNsmulIso' {V : Scheme.{u}} [IsLocallyNoetherian V]
    [IsNormal V] [CompactSpace V] {A : Divisor V} (hA : A.IsCartier) (m : ℕ) :
    haveI := hA.isInvertibleModule_divisorialSheaf
    (m • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule V A.divisorialSheaf (m : ℤ) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Stacks.Ample.tensorPowModuleZeroIso V A.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hA.nsmul n).divisorialSheafTensorIso hA).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Stacks.Ample.tensorPowModuleOneIso V A.divisorialSheaf).symm ≪≫
      Stacks.Ample.tensorPowModuleAddIso V A.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

/-- On a normal integral scheme with an ample Cartier divisor `A`, for a closed set `T` missing
the generic point there are `m ≥ 1` and a rational function `τ` with `div τ + m A` effective,
Cartier, and with support containing `T`. -/
private theorem exists_effective_supp_supset {Y S : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsAffine S] {f : Y ⟶ S}
    {A : Divisor Y} (hA : IsRelativelyAmpleCartier f A) {T : Set Y} (hT : IsClosed T)
    (hηT : genericPoint Y ∉ T) :
    ∃ m : ℕ, 0 < m ∧ ∃ τ : (RationalFunctions Y)ˣ, 0 ≤ principalDivisor τ + m • A ∧
      (principalDivisor τ + m • A).IsCartier ∧ T ⊆ (principalDivisor τ + m • A).supp := by
  classical
  obtain ⟨hAc, hamp⟩ := hA
  haveI := hAc.isInvertibleModule_divisorialSheaf
  have hL : Stacks.Ample.IsAmple Y A.divisorialSheaf :=
    Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))
  obtain ⟨n, hn, s, -, hSs, hsT⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      A.divisorialSheaf hL (Set.finite_singleton (genericPoint Y)) ⟨Tᶜ, hT.isOpen_compl⟩
      (fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact hηT)
  rw [Stacks.AmpleTheory.coe_powNonvanishingOpen] at hSs hsT
  have hMc : (n • A).IsCartier := hAc.nsmul n
  haveI := hMc.isInvertibleModule_divisorialSheaf
  let e : (n • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule Y A.divisorialSheaf (n : ℤ) :=
    divisorialSheafNsmulIso' hAc n
  let t' : Γ((n • A).divisorialSheaf, ⊤) := (e.symm.hom.app ⊤).hom s
  have hnv : Stacks.Ample.nonvanishingLocus (n • A).divisorialSheaf t' =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule Y A.divisorialSheaf (n : ℤ))
        s :=
    Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s
  let t : (n • A).divisorialSubmodule ⊤ := t'
  have ht : t ≠ 0 := by
    intro h0
    have h0' : t' = 0 := h0
    have hx' := hSs (Set.mem_singleton (genericPoint Y))
    rw [← hnv, h0', Stacks.Ample.nonvanishingLocus_zero] at hx'
    exact hx'
  have hsupp : Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule Y A.divisorialSheaf (n : ℤ)) s =
      (((n • A).zeroDivisor t ht).supp : Set Y)ᶜ :=
    hnv.symm.trans (Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor hMc t ht)
  refine ⟨n, hn, (Divisor.isUnit_sectionToRationalFunctions ht).unit, ?_, ?_, fun x hx => ?_⟩
  · have := (n • A).zeroDivisor_nonneg t ht
    rwa [Divisor.zeroDivisor_eq] at this
  · exact (Divisor.isCartier_principalDivisor _).add hMc
  · by_contra hxH
    have hxH' : x ∈ (((n • A).zeroDivisor t ht).supp : Set Y)ᶜ := by
      rw [Divisor.zeroDivisor_eq]; exact hxH
    have : x ∈ Stacks.Ample.nonvanishingLocus
        (Stacks.Ample.tensorPowModule Y A.divisorialSheaf (n : ℤ)) s := by
      rw [hsupp]; exact hxH'
    exact hsT this hx

/-- A prime divisor of `X` whose generic point maps into the support of an effective Cartier
divisor `B` has coefficient at least one in the pull-back of `B`. -/
private theorem one_le_coeff_of_isPullback_of_mem_supp {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (φ : X ⟶ Y) [IsDominant φ] {B : Divisor Y} (hBc : B.IsCartier) (hB0 : 0 ≤ B)
    {hB : ∀ Z : irreducibleComponents X, φ (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback φ hB B') (E : MMP.Mori.PrimeDivisor X)
    (hE : φ E.genericPoint ∈ B.supp) : 1 ≤ B'.coeff E := by
  set y := φ E.genericPoint with hy
  obtain ⟨U, hyU, ψ, hψ⟩ := hBc y
  obtain ⟨E₀, hE₀c, hE₀y⟩ := DivisorWithCoeffs.mem_supp_iff.1 hE
  have hyW : y ∈ E₀.component.1 := E₀.support_subset_component hE₀y
  have hψ' : ∀ E' : MMP.Mori.PrimeDivisor Y, y ∈ E'.support → 0 ≤ E'.ord ψ := fun E' hE' => by
    rw [← hψ E' ⟨y, hE', hyU⟩]
    exact Finsupp.le_def.1 hB0 E'
  obtain ⟨r, hr⟩ := exists_stalk_eq_of_forall_zero_le_ord hyW ψ hψ'
  have hmax : r ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
    by_contra hmr
    have hru : IsUnit r := by simpa using hmr
    have hspec : E₀.genericPoint ⤳ y := by
      rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact hE₀y
    have h0 : E₀.ord ψ = 0 := by
      rw [PrimeDivisor.ord_eq_ordUnit]
      refine E₀.ordUnit_eq_zero_of_isUnit (a := (Y.presheaf.stalkSpecializes hspec).hom r)
        (hru.map _) ?_
      rw [E₀.toComponent_stalkSpecializes hspec hyW r, hr]
      rfl
    exact hE₀c ((hψ E₀ ⟨y, hE₀y, hyU⟩).trans h0)
  have hψK : rationalFunctionsEquivFunctionField Y ψ ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have hr' : algebraMap (Y.presheaf.stalk y) Y.functionField r =
      rationalFunctionsEquivFunctionField Y ψ := by
    rw [← MMP.Mori.algebraMap_stalkSpecializes
      ((isGenericPoint_componentGenericPoint Y E₀.component).specializes hyW) r]
    change (Y.presheaf.stalkSpecializes _).hom ((stalkToRationalFunctions Y hyW).hom r) = _
    rw [hr]
    have := Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
      E₀.component (rationalFunctionsEquivFunctionField Y ψ)
    rw [RingEquiv.symm_apply_apply] at this
    exact this
  have hcoeff := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' φ h hψ E hyU
  rw [hcoeff, ← hr', MMP.Mori.functionFieldMap_algebraMap_stalk]
  set g := algebraMap (X.presheaf.stalk E.genericPoint) X.functionField
    ((φ.stalkMap E.genericPoint).hom r) with hg
  have hg0 : g ≠ 0 := by
    have : functionFieldMap φ (algebraMap (Y.presheaf.stalk y) Y.functionField r) ≠ 0 := by
      rw [hr']; exact (map_ne_zero_iff _ (functionFieldMap φ).injective).2 hψK
    rwa [MMP.Mori.functionFieldMap_algebraMap_stalk] at this
  have hlt : E.divisorialValuation g < 1 :=
    (E.divisorialValuation_algebraMap_lt_one_iff _).2 (map_nonunit (φ.stalkMap E.genericPoint).hom r
      hmax)
  rw [E.divisorialValuation_eq_exp_neg_ord hg0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  omega

private theorem exists_section_of_forall_ord {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X) (g : X.functionField)
    (h : ∀ E : MMP.Mori.PrimeDivisor X, g = 0 ∨ -D.coeff E ≤ X.ord g E.genericPoint) :
    ∃ σ : D.divisorialSubmodule ⊤,
      rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ) = g := by
  have hmem := (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' D ⊤ g).2
    (fun E _ => h E)
  refine ⟨⟨_, hmem⟩, ?_⟩
  simp [Divisor.sectionToRationalFunctions]

/-- The pull-back of a positive integral multiple of a `ℚ`-divisor. -/
private theorem isPullback_zsmul_nat {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : QDivisor Y}
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (h : B.IsPullback f hB B') (N : ℕ) (hN : 0 < N)
    (hBN : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ ((N : ℤ) • B).supp) :
    ((N : ℤ) • B).IsPullback f hBN ((N : ℤ) • B') := by
  intro m hm D hD hDc
  obtain ⟨D', hD'q, hD'p⟩ := h (m * N) (Nat.mul_pos hm hN) D (by
    rw [hD, smul_smul]; push_cast; rfl) hDc
  refine ⟨D', ?_, hD'p⟩
  rw [hD'q, smul_smul]; push_cast; rfl

/-- Nonzero rational functions `φ₁, φ₂` on `X'` with `div φ_j + N(M + E') ≥ 0` have a ratio in
`f^* k(Y)`: they come from global sections of `𝒪_X(N L)`. -/
private theorem ratio_mem_range_of_nonneg {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hX : IsNormalVariety k sX) {L : Divisor X} {m₀ : ℕ}
    {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] {μ : X' ⟶ X} [IsDominant μ]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : X' ⟶ Y} [IsDominant f] {A : Divisor Y} {u : (RationalFunctions X')ˣ}
    (hI : L.IsIitakaFibration sX m₀ sX' μ sY f A u)
    (hL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor L).supp)
    {M : QDivisor X'} (hM : (Divisor.toQDivisor L).IsPullback μ hL M)
    {E' : QDivisor X'} (hE' : 0 ≤ E')
    (hμE' : RationalMap.transformDivisor (X := X') μ.toRationalMap E' = 0)
    {N : ℕ} (hN : 0 < N) {φ₁ φ₂ : X'.functionField} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hφ₁ : ∀ Q : MMP.Mori.PrimeDivisor X',
      0 ≤ (X'.ord φ₁ Q.genericPoint : ℚ) + N * M.coeff Q + N * E'.coeff Q)
    (hφ₂ : ∀ Q : MMP.Mori.PrimeDivisor X',
      0 ≤ (X'.ord φ₂ Q.genericPoint : ℚ) + N * M.coeff Q + N * E'.coeff Q) :
    φ₁ / φ₂ ∈ (functionFieldMap f).range := by
  have hX' : IsNormalVariety k (μ ≫ sX) := by
    rw [hI.comp_eq]; exact ⟨hI.isSmoothVariety.toIsVariety, inferInstance⟩
  haveI : IsProper μ := (IsProjectiveMorphism.isProjective hI.isProjectiveMorphism).isProper
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  -- the scaled data
  set LN : QDivisor X := (N : ℤ) • Divisor.toQDivisor L with hLN
  have hLq : LN.IsQCartier := by
    refine ⟨m₀, by have := hI.one_le; omega, N • (m₀ • L), ?_, hI.isCartier_nsmul.nsmul N⟩
    rw [hLN, map_nsmul, map_nsmul, smul_comm, natCast_zsmul, natCast_zsmul, ← natCast_zsmul]
  have hLN0 : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ LN.supp :=
    fun Z hZ => hL Z (by rwa [hLN, QDivisor.supp_zsmul hN0] at hZ)
  have hLN' := isPullback_zsmul_nat hM N hN hLN0
  have hEN : (0 : QDivisor X') ≤ (N : ℤ) • E' := by
    rw [natCast_zsmul]; exact nsmul_nonneg hE' N
  have hgE : RationalMap.transformDivisor (X := X') μ.toRationalMap ((N : ℤ) • E') = 0 := by
    rw [map_zsmul, hμE', smul_zero]
  have hbij := hI.isBirationalMorphism.functionFieldMap_bijective
  obtain ⟨s₁, hs₁⟩ := hbij.2 φ₁
  obtain ⟨s₂, hs₂⟩ := hbij.2 φ₂
  have hs₁0 : s₁ ≠ 0 := by rintro rfl; exact h₁ (by rw [← hs₁, map_zero])
  have hs₂0 : s₂ ≠ 0 := by rintro rfl; exact h₂ (by rw [← hs₂, map_zero])
  have hc : ∀ (B : QDivisor X') (Q : MMP.Mori.PrimeDivisor X'),
      (((N : ℤ) • B).coeff Q : ℚ) = N * B.coeff Q := fun B Q => by
    simp [DivisorWithCoeffs.coeff_smul]
  have key : ∀ (s : X.functionField), s ≠ 0 → (∀ Q : MMP.Mori.PrimeDivisor X',
      0 ≤ (X'.ord (functionFieldMap μ s) Q.genericPoint : ℚ) + N * M.coeff Q + N * E'.coeff Q) →
      ∃ σ : (DivisorWithCoeffs.roundDown (N • Divisor.toRDivisor L)).divisorialSubmodule ⊤,
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ) = s :=
    fun s hs hh => by
    have h3 := (ord_add_pullback_add_exceptional_nonneg_iff hX μ hX' hI.isBirationalMorphism hLq
      hLN0 hLN' hEN hgE hs).1 (fun Q => by rw [hc, hc]; exact hh Q)
    refine exists_section_of_forall_ord _ s fun E => Or.inr ?_
    have h4 := h3 E
    have h5 : LN.coeff E = N * (L.coeff E : ℚ) := by simp [hLN, DivisorWithCoeffs.coeff_smul]
    have h6 : (DivisorWithCoeffs.roundDown (N • Divisor.toRDivisor L)).coeff E =
        N * L.coeff E := by
      simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul,
        Divisor.coeff_toRDivisor, nsmul_eq_mul]
      rw [show ((N : ℝ) * (L.coeff E : ℝ)) = (((N * L.coeff E : ℤ)) : ℝ) by push_cast; ring,
        Int.floor_intCast]
    rw [h6]
    rw [h5] at h4
    have h7 : ((-(N * L.coeff E) : ℤ) : ℚ) ≤ (X.ord s E.genericPoint : ℚ) := by
      push_cast; linarith
    exact_mod_cast h7
  obtain ⟨σ₁, hσ₁⟩ := key s₁ hs₁0 (by rw [hs₁]; exact hφ₁)
  obtain ⟨σ₂, hσ₂⟩ := key s₂ hs₂0 (by rw [hs₂]; exact hφ₂)
  have hσ₂0 : σ₂ ≠ 0 := fun h => hs₂0 (by
    rw [← hσ₂, h]; simp [Divisor.sectionToRationalFunctions])
  have hσ₁0 : σ₁ ≠ 0 := fun h => hs₁0 (by
    rw [← hσ₁, h]; simp [Divisor.sectionToRationalFunctions])
  have hne : (DivisorWithCoeffs.roundDown (N • Divisor.toRDivisor L)).divisorialSubmodule ⊤ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨σ₁.1, σ₁.2, fun h => hσ₁0 (Subtype.ext h)⟩
  letI := functionFieldAlgebra sX
  have hmem := hI.functionFieldMap_mem_range N hN hne
    (rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ₁) /
      rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ₂))
    (IntermediateField.subset_adjoin _ _ ⟨σ₁, σ₂, hσ₂0, rfl⟩)
  rw [hσ₁, hσ₂, map_div₀, hs₁, hs₂] at hmem
  exact hmem

/-- Twisting by a power of `f^* τ` and of `u` makes two horizontal sections global. -/
private theorem exists_twist {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {L : Divisor X} {m₀ : ℕ}
    {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] {μ : X' ⟶ X} [IsDominant μ]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : X' ⟶ Y} [IsDominant f] {A : Divisor Y} {u : (RationalFunctions X')ˣ}
    (hI : L.IsIitakaFibration sX m₀ sX' μ sY f A u)
    (hL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor L).supp)
    {M : QDivisor X'} (hM : (Divisor.toQDivisor L).IsPullback μ hL M)
    {E' : QDivisor X'} (hE' : 0 ≤ E')
    {i : ℕ} {ψ₁ ψ₂ : X'.functionField} (h₁ : ψ₁ ≠ 0) (h₂ : ψ₂ ≠ 0)
    (hψ₁ : ∀ Q : MMP.Mori.PrimeDivisor X', MMP.Mori.PrimeDivisor.IsHorizontal f Q →
      0 ≤ (X'.ord ψ₁ Q.genericPoint : ℚ) + i * M.coeff Q + i * E'.coeff Q)
    (hψ₂ : ∀ Q : MMP.Mori.PrimeDivisor X', MMP.Mori.PrimeDivisor.IsHorizontal f Q →
      0 ≤ (X'.ord ψ₂ Q.genericPoint : ℚ) + i * M.coeff Q + i * E'.coeff Q) :
    ∃ (N : ℕ) (θ : X'.functionField), i ≤ N ∧ θ ≠ 0 ∧
      (∀ Q : MMP.Mori.PrimeDivisor X',
        0 ≤ (X'.ord (ψ₁ * θ) Q.genericPoint : ℚ) + N * M.coeff Q + N * E'.coeff Q) ∧
      (∀ Q : MMP.Mori.PrimeDivisor X',
        0 ≤ (X'.ord (ψ₂ * θ) Q.genericPoint : ℚ) + N * M.coeff Q + N * E'.coeff Q) := by
  classical
  -- the bad prime divisors
  set g₁ : MMP.Mori.PrimeDivisor X' → ℚ :=
    fun Q => (X'.ord ψ₁ Q.genericPoint : ℚ) + i * M.coeff Q + i * E'.coeff Q with hg₁
  set g₂ : MMP.Mori.PrimeDivisor X' → ℚ :=
    fun Q => (X'.ord ψ₂ Q.genericPoint : ℚ) + i * M.coeff Q + i * E'.coeff Q with hg₂
  set Bad : Set (MMP.Mori.PrimeDivisor X') := {Q | g₁ Q < 0 ∨ g₂ Q < 0} with hBad
  have hfin : Bad.Finite := by
    have hord : ∀ ψ : X'.functionField, ψ ≠ 0 →
        {Q : MMP.Mori.PrimeDivisor X' | X'.ord ψ Q.genericPoint ≠ 0}.Finite := by
      intro ψ hψ
      let φ : (RationalFunctions X')ˣ :=
        Units.map (rationalFunctionsEquivFunctionField X').symm.toMonoidHom (Units.mk0 ψ hψ)
      have hφ : rationalFunctionsEquivFunctionField X' φ = ψ := by simp [φ]
      refine (finite_ord_ne_zero φ).subset fun Q hQ => ?_
      simp only [Set.mem_setOf_eq] at hQ ⊢
      rwa [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
        hφ]
    have hM0 : {Q : MMP.Mori.PrimeDivisor X' | M.coeff Q ≠ 0}.Finite :=
      M.support.finite_toSet.subset fun Q hQ => Finsupp.mem_support_iff.2 hQ
    have hE0 : {Q : MMP.Mori.PrimeDivisor X' | E'.coeff Q ≠ 0}.Finite :=
      E'.support.finite_toSet.subset fun Q hQ => Finsupp.mem_support_iff.2 hQ
    refine ((hord ψ₁ h₁).union ((hord ψ₂ h₂).union (hM0.union hE0))).subset fun Q hQ => ?_
    by_contra hQ'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hQ'
    obtain ⟨a1, a2, a3, a4⟩ := hQ'
    rcases hQ with h | h
    · simp [hg₁, a1, a3, a4] at h
    · simp [hg₂, a2, a3, a4] at h
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ Q ∈ Bad, -(g₁ Q) ≤ c ∧ -(g₂ Q) ≤ c := by
    refine ⟨hfin.toFinset.sup fun Q => ⌈-(g₁ Q)⌉₊ ⊔ ⌈-(g₂ Q)⌉₊, fun Q hQ => ?_⟩
    have hle := Finset.le_sup (f := fun Q => ⌈-(g₁ Q)⌉₊ ⊔ ⌈-(g₂ Q)⌉₊) (hfin.mem_toFinset.2 hQ)
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (le_sup_left.trans hle)),
      (Nat.le_ceil _).trans (by exact_mod_cast (le_sup_right.trans hle))⟩
  -- the closed set over which the bad divisors lie
  set T : Set Y := ⋃ Q ∈ Bad, closure {f Q.genericPoint} with hT
  have hTc : IsClosed T := hfin.isClosed_biUnion fun Q _ => isClosed_closure
  have hηT : genericPoint Y ∉ T := by
    intro hη
    obtain ⟨Q, hQ, hηQ⟩ := Set.mem_iUnion₂.1 hη
    have hQh : ¬ MMP.Mori.PrimeDivisor.IsHorizontal f Q := by
      intro hh
      rcases hQ with h | h
      · exact absurd (hψ₁ Q hh) (not_le.2 h)
      · exact absurd (hψ₂ Q hh) (not_le.2 h)
    apply hQh
    have hsp : f Q.genericPoint ⤳ genericPoint Y := specializes_iff_mem_closure.2 hηQ
    have heq : f Q.genericPoint = genericPoint Y := (hsp.antisymm (genericPoint_specializes _)).eq
    have hmem : genericPoint Y ∈ f '' (Q.support : Set X') :=
      ⟨Q.genericPoint, by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, heq⟩
    refine dense_iff_closure_eq.2 ?_
    have := (genericPoint_spec Y).def
    refine Set.eq_univ_of_univ_subset ?_
    rw [← this]
    exact closure_mono (Set.singleton_subset_iff.2 hmem)
  -- an effective divisor `div τ + m A` through `T`, and its pull-back
  obtain ⟨m, hm, τ, hP₀, hPc, hTP⟩ :=
    exists_effective_supp_supset hI.isRelativelyAmpleCartier hTc hηT
  obtain ⟨hLμ, hAf, PP, QQ, hPP, hQQ, h4⟩ := hI.exists_isPullback
  have hAc : A.IsCartier := hI.isRelativelyAmpleCartier.1
  have hnotin : ∀ (D : Divisor Y) (Z : irreducibleComponents X'),
      f (componentGenericPoint X' Z) ∉ D.supp :=
    fun D Z => map_componentGenericPoint_notMem_supp_of_isDominant f D Z
  have hprc := Divisor.isCartier_principalDivisor τ
  obtain ⟨R₀, hR₀⟩ := hprc.exists_isPullback (f := f) (hnotin _)
  have hmAc : ((m : ℤ) • A).IsCartier := by rw [natCast_zsmul]; exact hAc.nsmul m
  have hP₁pb : (principalDivisor τ + m • A).IsPullback f (hnotin _) (R₀ + (m : ℤ) • QQ) :=
    IsPullback.of_eq (by rw [natCast_zsmul])
      (IsPullback.add hprc hmAc (hnotin _) hR₀ (hQQ.zsmul hAc (m : ℤ) (hnotin _)))
  have hnn : ∀ Q' : MMP.Mori.PrimeDivisor X', 0 ≤ (R₀ + (m : ℤ) • QQ).coeff Q' := fun Q' =>
    MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤) hPc
      (fun P _ => Finsupp.le_def.1 hP₀ P) hP₁pb Q' ((Q'.genericPoint_mem_iff _).mp trivial)
  have hpos : ∀ Q' ∈ Bad, 1 ≤ (R₀ + (m : ℤ) • QQ).coeff Q' := fun Q' hQ' =>
    one_le_coeff_of_isPullback_of_mem_supp f hPc hP₀ hP₁pb Q'
      (hTP (Set.mem_iUnion₂.2 ⟨Q', hQ', subset_closure rfl⟩))
  set τK := rationalFunctionsEquivFunctionField Y τ with hτK
  set uK := rationalFunctionsEquivFunctionField X' (u : RationalFunctions X') with huK
  have hτ0 : functionFieldMap f τK ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap f).injective).2
      (τ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have hu0 : uK ≠ 0 := (u.isUnit.map (rationalFunctionsEquivFunctionField X')).ne_zero
  have hRc : ∀ Q' : MMP.Mori.PrimeDivisor X', (R₀ + (m : ℤ) • QQ).coeff Q' =
      X'.ord (functionFieldMap f τK) Q'.genericPoint + m * QQ.coeff Q' := by
    intro Q'
    have h1 := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' f hR₀
      (Divisor.isLocalEquation_principalDivisor τ ⊤) Q' trivial
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, h1]
    simp [hτK]
  have hPPq : ∀ Q' : MMP.Mori.PrimeDivisor X', (PP.coeff Q' : ℚ) = m₀ * M.coeff Q' := by
    intro Q'
    obtain ⟨D', hD'q, hD'p⟩ := hM m₀ (by have := hI.one_le; omega) (m₀ • L)
      (by rw [map_nsmul, natCast_zsmul]) hI.isCartier_nsmul
    have hD' : D' = PP := hD'p.eq hI.isCartier_nsmul hPP
    subst hD'
    have := congrArg (fun G : QDivisor X' => G.coeff Q') hD'q
    simpa [DivisorWithCoeffs.coeff_smul] using this
  have h4' : ∀ Q' : MMP.Mori.PrimeDivisor X',
      0 ≤ PP.coeff Q' - QQ.coeff Q' - X'.ord uK Q'.genericPoint := by
    intro Q'
    have h5 : (principalDivisor u).coeff Q' = X'.ord uK Q'.genericPoint := by
      rw [coeff_principalDivisor,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
    have := Finsupp.le_def.1 h4 Q'
    have e : (PP - QQ - principalDivisor u) Q' =
        PP.coeff Q' - QQ.coeff Q' - (principalDivisor u).coeff Q' := by
      simp [Finsupp.sub_apply, DivisorWithCoeffs.coeff]
    rw [← h5]
    simpa [e] using this
  have hθ0 : functionFieldMap f τK ^ (c : ℤ) * uK ^ (-((c * m : ℕ) : ℤ)) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hτ0) (zpow_ne_zero _ hu0)
  have hθord : ∀ z : X', X'.ord (functionFieldMap f τK ^ (c : ℤ) * uK ^ (-((c * m : ℕ) : ℤ))) z =
      c * X'.ord (functionFieldMap f τK) z - (c * m : ℕ) * X'.ord uK z := by
    intro z
    rw [Scheme.ord_mul (zpow_ne_zero _ hτ0) (zpow_ne_zero _ hu0), MMP.Mori.ord_zpow z hτ0,
      MMP.Mori.ord_zpow z hu0]
    ring
  have core : ∀ ψ : X'.functionField, ψ ≠ 0 →
      (∀ Q' : MMP.Mori.PrimeDivisor X', 0 ≤ (X'.ord ψ Q'.genericPoint : ℚ) + i * M.coeff Q' +
        i * E'.coeff Q' + c * (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ)) →
      ∀ Q' : MMP.Mori.PrimeDivisor X',
        0 ≤ (X'.ord (ψ * (functionFieldMap f τK ^ (c : ℤ) * uK ^ (-((c * m : ℕ) : ℤ))))
          Q'.genericPoint : ℚ) + ((i + c * m * m₀ : ℕ) : ℚ) * M.coeff Q' +
          ((i + c * m * m₀ : ℕ) : ℚ) * E'.coeff Q' := by
    intro ψ hψ hb Q'
    rw [Scheme.ord_mul hψ hθ0, hθord]
    have hb' := hb Q'
    rw [hRc] at hb'
    have h4q : (0 : ℚ) ≤ (PP.coeff Q' : ℚ) - QQ.coeff Q' - X'.ord uK Q'.genericPoint := by
      exact_mod_cast h4' Q'
    have hPq := hPPq Q'
    have hEq : 0 ≤ E'.coeff Q' := hE' Q'
    rw [hPq] at h4q
    have h6 : (0 : ℚ) ≤ (c * m : ℕ) * ((m₀ : ℚ) * M.coeff Q' - QQ.coeff Q' -
        X'.ord uK Q'.genericPoint) := mul_nonneg (Nat.cast_nonneg _) h4q
    have h7 : (0 : ℚ) ≤ ((c * m : ℕ) : ℚ) * m₀ * E'.coeff Q' := by positivity
    push_cast at hb' h6 h7 ⊢
    linarith
  have hb₁ : ∀ Q' : MMP.Mori.PrimeDivisor X', 0 ≤ g₁ Q' + c * (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by
    intro Q'
    by_cases hQ' : g₁ Q' < 0
    · have hB : Q' ∈ Bad := Or.inl hQ'
      have h1 := (hc Q' hB).1
      have h2 : (1 : ℚ) ≤ (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by exact_mod_cast hpos Q' hB
      have h3 : (c : ℚ) ≤ c * (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by
        nlinarith [(Nat.cast_nonneg c : (0 : ℚ) ≤ c)]
      linarith
    · have hQ' := not_lt.1 hQ'
      exact add_nonneg hQ' (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hnn Q'))
  have hb₂ : ∀ Q' : MMP.Mori.PrimeDivisor X', 0 ≤ g₂ Q' + c * (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by
    intro Q'
    by_cases hQ' : g₂ Q' < 0
    · have hB : Q' ∈ Bad := Or.inr hQ'
      have h1 := (hc Q' hB).2
      have h2 : (1 : ℚ) ≤ (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by exact_mod_cast hpos Q' hB
      have h3 : (c : ℚ) ≤ c * (((R₀ + (m : ℤ) • QQ).coeff Q' : ℤ) : ℚ) := by
        nlinarith [(Nat.cast_nonneg c : (0 : ℚ) ≤ c)]
      linarith
    · have hQ' := not_lt.1 hQ'
      exact add_nonneg hQ' (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hnn Q'))
  exact ⟨i + c * m * m₀, _, Nat.le_add_right _ _, hθ0, core ψ₁ h₁ hb₁, core ψ₂ h₂ hb₂⟩

/-- **Horizontal sections of an Iitaka fibration have rank at most one.** Let
`(m₀, X', μ, Y, f, A, u)` be an Iitaka fibration of a divisor `L` on a normal variety `X`, `M` the
pull-back `μ^*L`, and `E' ≥ 0` a `ℚ`-divisor on `X'` with `μ_*E' = 0`. Then for every integer
`i ≥ 1`, the horizontal sections `V(f, i(M + E'))` form a `k(Y)`-subspace of `k(X')` of rank at
most one. -/
@[mmp "lem_iit_horizontal_rank_one"]
public theorem IsIitakaFibration.rank_horizontalSections_le_one {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hX : IsNormalVariety k sX) {L : Divisor X} {m₀ : ℕ}
    {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] {μ : X' ⟶ X} [IsDominant μ]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : X' ⟶ Y} [IsDominant f] {A : Divisor Y} {u : (RationalFunctions X')ˣ}
    (hI : L.IsIitakaFibration sX m₀ sX' μ sY f A u)
    (hL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor L).supp)
    {M : QDivisor X'} (hM : (Divisor.toQDivisor L).IsPullback μ hL M)
    {E' : QDivisor X'} (hE' : 0 ≤ E')
    (hμE' : RationalMap.transformDivisor (X := X') μ.toRationalMap E' = 0)
    {i : ℕ} (hi : 0 < i) :
    letI := functionFieldMapAlgebra f
    Module.rank Y.functionField (horizontalSections f (i • (M + E'))) ≤ 1 := by
  letI := functionFieldMapAlgebra f
  -- horizontal sections satisfy `ord_Q ψ + i (M + E')_Q ≥ 0` along horizontal `Q`
  have hord : ∀ ψ : X'.functionField, ψ ∈ horizontalSections f (i • (M + E')) → ψ ≠ 0 →
      ∀ Q : MMP.Mori.PrimeDivisor X', MMP.Mori.PrimeDivisor.IsHorizontal f Q →
        0 ≤ (X'.ord ψ Q.genericPoint : ℚ) + i * M.coeff Q + i * E'.coeff Q := by
    intro ψ hψ hψ0 Q hQ
    have h : Q.divisorialValuation ψ ≤ WithZero.exp ⌊(i • (M + E')).coeff Q⌋ := hψ Q hQ
    rw [Q.divisorialValuation_eq_exp_neg_ord hψ0, WithZero.exp_le_exp] at h
    have h2 : ((⌊(i • (M + E')).coeff Q⌋ : ℤ) : ℚ) ≤ (i • (M + E')).coeff Q := Int.floor_le _
    have h3 : (i • (M + E')).coeff Q = i * M.coeff Q + i * E'.coeff Q := by
      simp [DivisorWithCoeffs.coeff_smul, mul_add]
    have h4 : ((-(X'.ord ψ Q.genericPoint) : ℤ) : ℚ) ≤ ((⌊(i • (M + E')).coeff Q⌋ : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at h4
    linarith
  -- the ratio of two nonzero horizontal sections lies in `f^* k(Y)`
  have key : ∀ ψ₁ ψ₂ : X'.functionField, ψ₁ ∈ horizontalSections f (i • (M + E')) →
      ψ₂ ∈ horizontalSections f (i • (M + E')) → ψ₁ ≠ 0 → ψ₂ ≠ 0 →
      ψ₁ / ψ₂ ∈ (functionFieldMap f).range := by
    intro ψ₁ ψ₂ h1 h2 h10 h20
    obtain ⟨N, θ, hiN, hθ, hN1, hN2⟩ :=
      exists_twist hI hL hM hE' h10 h20 (hord ψ₁ h1 h10) (hord ψ₂ h2 h20)
    rw [← mul_div_mul_right ψ₁ ψ₂ hθ]
    exact ratio_mem_range_of_nonneg hX hI hL hM hE' hμE' (by omega) (mul_ne_zero h10 hθ)
      (mul_ne_zero h20 hθ) hN1 hN2
  by_cases hex : ∃ v₀ ∈ horizontalSections f (i • (M + E')), v₀ ≠ 0
  · obtain ⟨v₀, hv₀, hv₀0⟩ := hex
    refine rank_le_one_iff.2 ⟨⟨v₀, hv₀⟩, fun v => ?_⟩
    by_cases hv0 : v.1 = 0
    · exact ⟨0, by ext; simp [hv0]⟩
    · obtain ⟨r, hr⟩ := key v.1 v₀ v.2 hv₀ hv0 hv₀0
      refine ⟨r, Subtype.ext ?_⟩
      change functionFieldMap f r * v₀ = v.1
      rw [hr, div_mul_cancel₀ _ hv₀0]
  · push Not at hex
    refine rank_le_one_iff.2 ⟨0, fun v => ⟨0, ?_⟩⟩
    ext
    simp [hex v.1 v.2]

end MMP.Mori.Divisor
