module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.Flip.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Divisor.Birational.PulledBackSheafDivisor
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.PicardNumberOneRay
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RealLcRayLength
public import MMP.AlgebraicGeometry.MMP.Contraction.RealRayLineBundleDescent
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent

/-!
# Numerically trivial divisors descend along contractions of relative Picard number one

Let `f : X ⟶ Z` be a contraction of normal projective varieties with `ρ(X/Z) = 1`, let `(X, Δ)`
be a log canonical pair with `-(K_X + Δ)` `f`-ample, and suppose some `(X, Δ₀)` is Kawamata log
terminal. Then every numerically `f`-trivial `ℝ`-Cartier divisor `N` on `X` is, up to a real
combination of principal divisors, the pull-back of an `ℝ`-Cartier divisor on `Z`:
`N = f^*D_Z + ∑ᵢ cᵢ div(ψᵢ)`.

The cone `NE̅(X/Z)` is a single `(K_X + Δ)`-negative extremal ray `R` spanned by a rational curve
`Σ`, and `(f, id_Z)` is a contraction of `R`; these are
`Flips.IsRelativelyAntiAmple.isExtremalRay_relativeClosedConeOfCurves` and
`Flips.IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay`. A presentation of
`N` by Cartier divisors is rearranged into a real combination of Cartier divisors `N_j` with
`N_j · Σ = 0`. Each `𝒪_X(N_j)` is then isomorphic to the pull-back of an invertible sheaf on `Z`
([KollarMori], Theorem 3.7(4)), which is
`Flips.IsLogCanonical.exists_isInvertible_iso_pullback_of_isRelativeContractionOfFace`, so
`N_j = f^*M_j + div(ψ_j)` with `M_j` Cartier on `Z`.

## Main results

* `Flips.IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor`:
  a numerically `f`-trivial `ℝ`-Cartier divisor is `f^*D_Z + ∑ᵢ cᵢ div(ψᵢ)`.

## Implementation notes

[BCHM] fixes one canonical divisor `K_X`; here `K` is a canonical divisor of dimension `n` shared
by the log canonical pair `(X, Δ)` and the Kawamata log terminal pair `(X, Δ₀)`, and `-(K + Δ)` is
`f`-ample for this `K`. Log canonicity `Flips.IsLogCanonical` contains that `(X, Δ)` is a log pair
(`BCHM.IsLogPair`) and that `X` is a normal variety.

A morphism of projective varieties is `Mori.IsProjectiveSetting`, which includes that the base
field is algebraically closed of characteristic zero; [BCHM] works over `ℂ`. The pull-back `f^*D_Z`
is an `ℝ`-divisor `G` with `Flips.IsRCartierPullback f D_Z G`; this carries a presentation of `D_Z`
by Cartier divisors, so `D_Z` is `ℝ`-Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 3.7, 3.25(4)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A real combination of elements of an abelian group which has degree zero against a
homomorphism to `ℤ` is a real combination of elements of the kernel. -/
private theorem exists_combination_of_sum_mul_eq_zero {H T : Type*} [AddCommGroup H]
    [AddCommGroup T] [Module ℝ T]
    (ι : H →+ T) (φ : H →+ ℤ) {m : ℕ} (s : Fin m → ℝ) (M : Fin m → H)
    (h : ∑ j, s j * (φ (M j) : ℝ) = 0) :
    ∃ (m' : ℕ) (c : Fin m' → ℝ) (Nn : Fin m' → H), (∀ j, φ (Nn j) = 0) ∧
      ∑ j, s j • ι (M j) = ∑ j, c j • ι (Nn j) := by
  classical
  by_cases hz : ∀ j, φ (M j) = 0
  · exact ⟨m, s, M, hz, rfl⟩
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have ha : (φ (M i) : ℝ) ≠ 0 := by exact_mod_cast hi
    refine ⟨m, fun j => s j / φ (M i), fun j => φ (M i) • M j - φ (M j) • M i, fun j => ?_, ?_⟩
    · simp only [map_sub, map_zsmul, smul_eq_mul]; ring
    · have key : ∀ j, (s j / (φ (M i) : ℝ)) • ι (φ (M i) • M j - φ (M j) • M i) =
          s j • ι (M j) - (s j * (φ (M j) : ℝ) / (φ (M i) : ℝ)) • ι (M i) := by
        intro j
        simp only [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_sub, smul_smul]
        congr 2
        · field_simp
        · ring
      simp only [key, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div, h, zero_div,
        zero_smul, sub_zero]

/-- The degree of the class of a contracted curve. -/
private theorem degree_relativeClass_eq {k : Type} [Field k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (C : ProperCurve sX)
    (hC : C.IsContractedBy f) :
    RelativeNumericalCurveClasses.degree sX f L (C.relativeClass f hC) = C.degree k L := by
  rw [ProperCurve.relativeClass, RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  exact OneCycle.degree_cycle ℝ L C

/-- **Numerically trivial divisors descend when `ρ = 1`.** Let `f : X ⟶ Z` be a contraction of
normal projective varieties with `ρ(X/Z) = 1`, let `(X, Δ)` be log canonical with `-(K + Δ)`
`f`-ample and `(X, Δ₀)` Kawamata log terminal, for a canonical divisor `K` of dimension `n`. If
`N` is a numerically `f`-trivial `ℝ`-Cartier divisor on `X`, then there are an `ℝ`-Cartier
divisor `D` on `Z`, reals `c_i` and units `ψ_i` of `k(X)` with
`N = f^*D + ∑ᵢ cᵢ div(ψᵢ)`. -/
@[mmp "lem_bcv_scaling_rho_one_descent"]
public theorem IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor
    {k : Type} [Field k] {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsLocallyNoetherian Z] [IsNormal Z]
    {f : X ⟶ Z} (hπ : IsProjectiveSetting k sX sZ f) (hZ : IsNormalVariety k sZ)
    (hf : IsContraction k sZ sX f) (hρ : relativePicardNumber sX f = 1)
    {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (hanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ))
    {N : RDivisor X} (hN : IsNumericallyTrivialOver k sX f N) :
    ∃ (D : RDivisor Z) (G : RDivisor X) (m : ℕ) (c : Fin m → ℝ)
      (ψ : Fin m → (RationalFunctions X)ˣ),
      IsRCartierPullback f D G ∧
        N = G + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
  classical
  have hcomp : f ≫ sZ = sX := hπ.comp_eq
  have hXp : AlgebraicGeometry.IsProjectiveVariety k sX := hπ.isProjectiveVariety_source
  have hZp : AlgebraicGeometry.IsProjectiveVariety k sZ := hπ.isProjectiveVariety_target
  haveI : CompactSpace Z := by
    haveI : QuasiCompact sZ := hZ.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨hR, m₀, r₀, L₀, hL₀, hD₀, hneg₀⟩ :=
    IsRelativelyAntiAmple.isExtremalRay_relativeClosedConeOfCurves hXp hZp hcomp hρ hanti
  have hneg : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ (relativeClosedConeOfCurves sX f : Set (RelativeNumericalCurveClasses sX f)),
          u ≠ 0 →
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX f (L j).divisorialSheaf u) < 0 :=
    ⟨m₀, r₀, L₀, hL₀, hD₀, fun u hu hu0 => hneg₀ u hu hu0⟩
  obtain ⟨S, hS, -, hSR, hS0, -⟩ :=
    IsLogCanonical.exists_isRationalCurve_relativeClass_mem_of_isExtremalRay hπ hΔ hΔ₀ hR hneg
  obtain ⟨-, v, hv0, hRv⟩ := id hR
  have hmemR : ∀ u ∈ (relativeClosedConeOfCurves sX f : Set (RelativeNumericalCurveClasses sX f)),
      ∃ c : ℝ, 0 ≤ c ∧ c • v = u := fun u hu => by
    rw [hRv] at hu
    exact hu
  have hCR : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy f), C.relativeClass f hC ∈
      (relativeClosedConeOfCurves sX f : Set (RelativeNumericalCurveClasses sX f)) :=
    fun C hC => by
      rw [coe_relativeClosedConeOfCurves]
      exact subset_closure (relativeClass_mem_relativeConeOfCurves hC)
  have hprop : ∀ (C : ProperCurve sX) (hC : C.IsContractedBy f),
      ∃ t : ℝ, C.relativeClass f hC = t • S.relativeClass f hS := fun C hC => by
    obtain ⟨cC, -, hcC⟩ := hmemR _ (hCR C hC)
    obtain ⟨cS, -, hcS⟩ := hmemR _ hSR
    have hcS0 : cS ≠ 0 := by
      rintro rfl
      exact hS0 (by rw [← hcS, zero_smul])
    refine ⟨cC / cS, ?_⟩
    rw [← hcC, ← hcS, smul_smul, div_mul_cancel₀ _ hcS0]
  have hdegzero : ∀ (L : X.Modules)
      [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L], S.degree k L = 0 →
      ∀ (C : ProperCurve sX) (hC : C.IsContractedBy f), C.degree k L = 0 := by
    intro L _ hSL C hC
    obtain ⟨t, ht⟩ := hprop C hC
    have h1 := degree_relativeClass_eq (k := k) L C hC
    rw [ht, map_smul, degree_relativeClass_eq (k := k) L S hS, hSL] at h1
    have : ((C.degree k L : ℤ) : ℝ) = 0 := by rw [← h1]; simp
    exact_mod_cast this
  have hψ : IsRelativeContractionOfFace f
      (relativeClosedConeOfCurves sX f : Set (RelativeNumericalCurveClasses sX f)) f (𝟙 Z) :=
    { isExtremalFace := hR.1
      isProjectiveMorphism := MMP.isProjectiveMorphism_of_isClosedImmersion (𝟙 Z)
      comp_eq := Category.comp_id f
      isIso_app := hf.isIso_app
      isContractedBy_iff := fun C hC => ⟨fun _ => hCR C hC, fun _ => hC⟩ }
  obtain ⟨⟨m, s, M, hM, hNM⟩, -, hN0⟩ := hN
  have hNM' : N = ∑ j, s j • Divisor.toRDivisor (M j) := by
    rw [hNM]; simp only [toRDivisor_eq_mapCoeffs]
  let φ : ↥(Divisor.cartierSubgroup (X := X)) →+ ℤ :=
    AddMonoidHom.mk' (fun D => D.1.degreeOn k sX S.ι S.dim_le (Divisor.mem_cartierSubgroup.mp D.2))
      fun D D' => Divisor.degreeOn_add k sX S.ι S.dim_le D.1 D'.1
        (Divisor.mem_cartierSubgroup.mp D.2) (Divisor.mem_cartierSubgroup.mp D'.2)
  let ι : ↥(Divisor.cartierSubgroup (X := X)) →+ RDivisor X :=
    (Divisor.toRDivisor (X := X)).comp (Divisor.cartierSubgroup (X := X)).subtype
  have hsum : ∑ j, s j * (φ ⟨M j, Divisor.mem_cartierSubgroup.mpr (hM j)⟩ : ℝ) = 0 := by
    choose d hd using fun j =>
      exists_isCartierIntersectionNumber (k := k) (sX := sX) S (M j) (hM j)
    have h := hN0 S hS m s M (∑ j, s j * d j) 0 Fin.elim0 Fin.elim0 0
      ⟨hM, d, hNM', hd, rfl⟩ ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hd j).eq_degreeOn]
    rfl
  obtain ⟨m', c, Nn, hNn0, hcomb⟩ := exists_combination_of_sum_mul_eq_zero ι φ s
    (fun j => ⟨M j, Divisor.mem_cartierSubgroup.mpr (hM j)⟩) hsum
  have hNNn : N = ∑ j, c j • Divisor.toRDivisor (Nn j).1 := by
    rw [hNM']; exact hcomb
  haveI : IsIntegral Z := hf.isVariety_target.toIsIntegral
  haveI : IsDominant f := MMP.Flips.isDominant_of_forall_isIso_app f hf.isIso_app
  have hdesc : ∀ j, ∃ (M' : Divisor Z) (hM' : M'.IsCartier) (ψ : (RationalFunctions X)ˣ),
      (Nn j).1 = M'.pullback hM'
        (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f M') +
        principalDivisor ψ := by
    intro j
    have hNc : (Nn j).1.IsCartier := Divisor.mem_cartierSubgroup.mp (Nn j).2
    haveI := hNc.isInvertibleModule_divisorialSheaf
    obtain ⟨LZ, hLZ, ⟨e⟩⟩ :=
      IsLogCanonical.exists_isInvertible_iso_pullback_of_isRelativeContractionOfFace hπ hΔ hΔ₀ hR
        hneg hψ (Nn j).1.divisorialSheaf
        (fun C hC _ => hdegzero _ (by exact hNn0 j) C hC)
    haveI : Stacks.Ample.IsInvertibleModule Z LZ := inferInstance
    obtain ⟨M', hM', -, ψ, hψ⟩ :=
      Divisor.exists_eq_pullback_add_principalDivisor_of_divisorialSheaf_iso f (Nn j).1 LZ e
    exact ⟨M', hM', ψ, hψ⟩
  choose M' hM' ψ hψeq using hdesc
  refine ⟨∑ j, c j • Divisor.toRDivisor (M' j),
    ∑ j, c j • Divisor.toRDivisor ((M' j).pullback (hM' j)
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (M' j))), m', c, ψ,
    ⟨m', c, M', fun j => (M' j).pullback (hM' j)
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (M' j)), hM', rfl,
      fun j => ⟨_, Divisor.isPullback_pullback (hM' j) _⟩, rfl⟩, ?_⟩
  rw [hNNn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hψeq j, map_add, smul_add]

end MMP.Flips
