module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EigensheafStalk
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EigenfunctionEffectivity
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalEffectivity
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EffectiveFunctionRegularForm
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatingDivisorOrderBound
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.InducedFibrationDiscrepancy
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.FunctionFieldFinite
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.InvariantFunctions
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatingDivisorOrderBound

/-!
# The first eigensheaf of a semistable root model has rank one

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective varieties with normalized
data `(b, φ, D)`, let `X̃` be its root cover, the normalization of `X` in
`L = k(X)[t]/(t^b - φ)`, and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of `f`,
with relative canonical divisor `K_{V/T}`, automorphisms `ĝ_V` (`g ∈ μ_b`) and root function
`ψ_V = ρ^* ψ ∈ k(V)`. The stalk at the generic point `η_T` of `T` of the first eigensheaf
`𝓕_1 ⊆ h_* 𝒪_V(K_{V/T})` is `{(h^* a) ψ_V : a ∈ k(T)}`.

A rational function `u` lies in the stalk exactly when `u ∘ ĝ_V = g u` for all `g ∈ μ_b` and
`div(u) + K_{V/T} ≥ 0` along every prime divisor meeting `h⁻¹(U)`, for some open `U ∋ η_T`. The
functions `(h^* a) ψ_V` satisfy both conditions by the adjunction formula on `V` and because the
boundary on `V` has non-positive coefficients along horizontal prime divisors. Conversely
`c = u / ψ_V` is invariant under the `ĝ_V`, hence comes from `k(X_T)`; the top form
`u (πρ)^* Ω` is regular on `V` over `T ∖ Σ_T`, and comparing orders along a prime divisor of a
finite cover of any divisor over `X_T` dominating `T` shows that `c` lies in `f_T^* k(T)`, using
that the fibration induced on `T` is klt-trivial.

## Main results

* `Flips.IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_one_iff`: a rational function
  `u ∈ k(V)` lies in the stalk of `𝓕_1` at `η_T` if and only if `u = (h^* a) ψ_V` for some
  `a ∈ k(T)`.

## Implementation notes

* For `s = 1` the fibre power `V^{(1)}` is `V` and `K^{(1)} = K_{V/T}`, so `𝓕_1` is the
  `𝒪_T`-submodule of `h_* 𝒪_V(K_{V/T})` whose sections over `U` are the sections `u` of
  `𝒪_V(K_{V/T})` over `h⁻¹(U)` with `u ∘ ĝ_V = g u` for all `g ∈ μ_b`.
  `Flips.IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_one_iff` describes `𝓕_1` on `V`
  itself: `K_{V/T}` is `Flips.relativeCanonicalDivisor` taken with the dominant morphism
  `ρ ≫ π : V ⟶ X`, and its sections over `h⁻¹(U)` are `Mori.Divisor.divisorialSubmodule`. The
  characterization for the fibre-power encoding `Flips.fibrePowerEigensheaf` (on
  `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`) is the case `s = 1` of
  `Flips.IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff`, which is deduced from
  `Flips.IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_one_iff`.
* The stalk at `η_T` is described inside `k(V)`. As `V` is integral and `h` dominant, every open
  `h⁻¹(U)` with `η_T ∈ U` contains the generic point of `V`, a section over it is determined by its
  germ `u ∈ k(V)`, and the condition `u ∘ ĝ_V = g u` only involves `u`; it is written with the map
  of function fields `AlgebraicGeometry.functionFieldMap` of `ĝ_V`, and `g ∈ k` acts through the
  `k`-structure `h ≫ s_T` of `V`. So `u` lies in the stalk when its restriction to `h⁻¹(U)` lies in
  `𝒪_V(K_{V/T})(h⁻¹(U))` for some open `U ∋ η_T`, and `u ∘ ĝ_V = g u` for every `g`.
* The root function `ψ_V = ρ^* ψ` is `Flips.rootFunction`, read in `k(V)` through
  `Mori.rationalFunctionsEquivFunctionField`, and the pull-back `h^* : k(T) → k(V)` is
  `AlgebraicGeometry.functionFieldMap h`.
* The instance arguments (irreducibility of `t^b - φ`, integrality of the root cover, dominance
  of `ρ` and `ρ ≫ π`, the conditions on `T`, `V` and `h`) and the Cartier property of
  `div_T(ω_T)` are those needed to state `K_{V/T}` and `ψ_V`; all hold for a semistable root
  model of a klt-trivial fibration with normalized data.
* [Ambro2004] works over `ℂ`; here the base is an algebraically closed field `k` of
  characteristic zero, with `μ_b = rootsOfUnity b k`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2, Lemma ex(4)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite

namespace MMP.Flips

open MMP.Mori

/-- The boundary of the fibration induced on a `ℚ`-Cartier pull-back is rational: if the real
pull-back of a `ℚ`-Cartier `ℚ`-divisor `P` is `K' + G` for a divisor `K'`, then `G` is the
`ℝ`-divisor of a `ℚ`-divisor. -/
private theorem exists_qDivisor_toRDivisor_eq {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] (ν : X' ⟶ X) [IsDominant ν] {P : QDivisor X} (hP : P.IsQCartier)
    {K' : Divisor X'} {G : RDivisor X'}
    (h : IsRCartierPullback ν (QDivisor.toRDivisor P) (Divisor.toRDivisor K' + G)) :
    ∃ B' : QDivisor X', QDivisor.toRDivisor B' = G := by
  obtain ⟨N, hN, D₀, hD₀, hD₀c⟩ := QDivisor.IsQCartier.exists_pos hP
  have h2 := isRCartierPullback_of_zsmul_eq ν hN hD₀c hD₀.symm
    ⟨_, Divisor.isPullback_pullback hD₀c (map_componentGenericPoint_notMem_supp_of_isDominant ν D₀)⟩
  have h3 := IsRCartierPullback.eq ν h h2
  refine ⟨(1 / (N : ℚ)) • Divisor.toQDivisor (D₀.pullback hD₀c
    (map_componentGenericPoint_notMem_supp_of_isDominant ν D₀)) - Divisor.toQDivisor K', ?_⟩
  ext E
  have h4 := congrArg (fun G : RDivisor X' => G.coeff E) h3
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul,
    smul_eq_mul] at h4
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toQDivisor, smul_eq_mul]
  push_cast
  linarith

/-- If `q` is dominant after precomposition with `p`, it is dominant. -/
private theorem isDominant_of_comp_right' {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    [IsDominant (p ≫ q)] : IsDominant q := by
  refine ⟨?_⟩
  have h : DenseRange (⇑(p ≫ q)) := IsDominant.denseRange
  have h2 : DenseRange (q ∘ p) := h
  exact DenseRange.of_comp h2

/-- If the span over `K` of a set `S ⊆ L` is one-dimensional and `1 ∈ S`, then every element of
`S` is the image of an element of `K`. -/
private theorem exists_algebraMap_eq_of_finrank_span_eq_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {S : Set L} (h : Module.finrank K (Submodule.span K S) = 1) (h1 : (1 : L) ∈ S)
    {c : L} (hc : c ∈ S) : ∃ a : K, algebraMap K L a = c := by
  have hne : (⟨1, Submodule.subset_span h1⟩ : Submodule.span K S) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp h ⟨c, Submodule.subset_span hc⟩
  refine ⟨a, ?_⟩
  have := congrArg Subtype.val ha
  simpa [Algebra.smul_def] using this

/-- **The first eigensheaf has rank one.** Let `f : (X, B) → Y` be a klt-trivial fibration of
normal projective varieties over an algebraically closed field of characteristic zero, with
normalized data `(b, φ, D)`, and `(T, ω_T, α, Σ_T, V, h, ρ, ν)` a semistable root model of `f`,
with relative canonical divisor `K_{V/T}` and root function `ψ_V`. Then `u ∈ k(V)` lies in the
stalk at the generic point of `T` of the first eigensheaf `𝓕_1 ⊆ h_* 𝒪_V(K_{V/T})` (that is,
`u` is a section of `𝒪_V(K_{V/T})` over `h⁻¹(U)` for some open `U ∋ η_T`, and
`u ∘ ĝ_V = g u` for all `g ∈ μ_b`) if and only if `u = (h^* a) ψ_V` for some `a ∈ k(T)`. -/
@[mmp "lem_msp_eigen_rank_one"]
public theorem IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_one_iff
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (u : V.functionField) :
    ((∃ U : T.Opens, genericPoint T ∈ U ∧
      (rationalFunctionsPresheaf V).map (homOfLE (le_top : h ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv V).symm
            ((rationalFunctionsEquivFunctionField V).symm u)) ∈
        (relativeCanonicalDivisor sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h).divisorialSubmodule
          (h ⁻¹ᵁ U)) ∧
      ∀ g : rootsOfUnity b k,
        functionFieldMap (gV g).hom u =
          (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) * u) ↔
      ∃ a : T.functionField,
        u = functionFieldMap h a *
          rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V) := by
  classical
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : k[X])).map (algebraMap k X.functionField)
    simpa using this
  have hψu : IsUnit (rationalFunctionsEquivFunctionField V
      (rootFunction b φ ρ : RationalFunctions V)) :=
    (rootFunction b φ ρ).isUnit.map _
  constructor
  · rintro ⟨⟨U, hUη, hmem⟩, heig⟩
    by_cases hu0 : u = 0
    · exact ⟨0, by rw [hu0, map_zero, zero_mul]⟩
    have hUne : (U : Set T).Nonempty := ⟨_, hUη⟩
    have hb0 : 0 < b := hf.2.2.2.2.2.2.1
    have hk : (Polynomial.X ^ b - 1 : k[X]).Splits := IsAlgClosed.splits _
    have hψeig := (hM.map_gV_eq_mul_and_ord_add_coeff_nonneg hf hφ hX hY hsplit hωT 1
      (rootFunction b φ ρ) (by rw [map_one, one_mul])).1
    have hinv : ∀ g : rootsOfUnity b k, functionFieldMap (gV g).hom
        (u * (rationalFunctionsEquivFunctionField V
          (rootFunction b φ ρ : RationalFunctions V))⁻¹) =
        u * (rationalFunctionsEquivFunctionField V
          (rootFunction b φ ρ : RationalFunctions V))⁻¹ := by
      intro g
      have hs0 : (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) ≠ 0 :=
        (((Units.isUnit (g : kˣ)).map (Scheme.ΓSpecIso (.of k)).inv.hom).map
          (h ≫ sT).appTop.hom |>.map (V.presheaf.germ ⊤ (genericPoint V) trivial).hom).ne_zero
      rw [map_mul, map_inv₀, heig g, hψeig g]
      have := hψu.ne_zero
      field_simp
    haveI hdomν : IsDominant ν :=
      (IsSemistableRootModel.exists_isDominant_and_finite_functionField hX hY hf.1 hφ hb0 hsplit
        hM).2.1.1
    obtain ⟨c', hc'⟩ := hM.mem_range_functionFieldMap_of_forall_eq hf.1.isIso_app hφ hb0 hk hinv
    have hu_eq : u = functionFieldMap ν c' * rationalFunctionsEquivFunctionField V
        (rootFunction b φ ρ : RationalFunctions V) := by
      rw [hc']
      have := hψu.ne_zero
      field_simp
    obtain ⟨hU₁ne, -, β, hβ, hreg⟩ :=
      IsSemistableRootModel.smul_pullbackRationalPluriForms_mem_range_topFormsMap hf hωT hM u
        hUne hmem (U₁ := U ⊓ (SigmaT.supp ⊔ (divisorOfForm ωT).supp).compl) rfl
    have hbound := fun (E : ProperDivisorOver k (νX ≫ sX))
        (hE : fT (E.f E.E.genericPoint) = genericPoint T) =>
      IsSemistableRootModel.valuation_le_exp_ceil hf hφ hX hY hM
        (U ⊓ (SigmaT.supp ⊔ (divisorOfForm ωT).supp).compl) hU₁ne c' u hu_eq β hβ
        (fun z hz => hreg z hz) E hE
    obtain ⟨-, eZ, -, -, hRC, -, -, -⟩ := id hM.isInducedFibration
    have hRC' : IsRCartierPullback νX (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) +
        B)) (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + BXT) := by
      simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using hRC
    obtain ⟨B', hB'⟩ := exists_qDivisor_toRDivisor_eq νX hf.2.2.2.2.2.1 hRC'
    subst hB'
    haveI : IsProper sT :=
      (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
    haveI : IsProper sY :=
      (IsProjectiveMorphism.isProjective hY.isProjective).isProper
    haveI : IsProper (α ≫ sY) := by rw [hM.α_comp_sY]; infer_instance
    haveI : IsProper α := IsProper.of_comp α sY
    haveI := hM.surjective_α
    haveI : IsDominant (ν ≫ fT) := by rw [hM.ν_comp_fT]; infer_instance
    haveI : IsDominant fT := isDominant_of_comp_right' ν fT
    have hKT := IsKltTrivialFibration.of_isInducedFibration hf
      ⟨hM.isProjectiveVariety_T.toIsVariety, inferInstance⟩ hM.α_comp_sY
      hM.finite_functionField hM.isInducedFibration
    obtain ⟨-, -, -, hΩ', -, -, -, -, -, hC1, hC2⟩ := hKT
    letI := functionFieldMapAlgebra fT
    obtain ⟨a, ha⟩ : ∃ a : T.functionField, algebraMap T.functionField XT.functionField a = c' := by
      refine exists_algebraMap_eq_of_finrank_span_eq_one hC2 ?_ ?_
      · rw [Set.mem_setOf_eq]
        intro E hE a ha
        have h0 := hC1 E hE a ha
        have h2 : (-1 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using h0)
        rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
      · rw [Set.mem_setOf_eq]
        intro E hE a ha
        obtain ⟨hK, hCC, hNC, E₂, ω, m, r, L, hEF, hdiv, hw⟩ := id ha
        have := E.isIntegral
        have := E.isLocallyNoetherian
        have := E.isNormal
        have := E.isDominant
        have := E.isProper
        have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
        choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f
          (hw.2.2.2.1 j)
        have h₁ : IsDiscrepancyWith (νX ≫ sX) n (QDivisor.toRDivisor B')
            (pullbackRationalPluriForms sX νX Ω) r L E
            ((E.toDivisorOver.ordPullback (pullbackRationalPluriForms sX νX Ω) : ℝ) -
              ∑ j, r j * (L' j).coeff E.E) :=
          ⟨hw.1, hw.2.1, hΩ', hw.2.2.2.1, by have := hw.2.2.2.2.1; rwa [hdiv] at this,
            L', fun j => ⟨_, hL' j⟩, rfl⟩
        have h2 := hw.eq h₁ hEF
        have h3 := IsKltTrivialFibration.eq_of_isDiscrepancyWith_of_isInducedFibration hf
          hM.isInducedFibration E hE r L _ h₁
        rw [h2, h3]
        exact hbound E hE
    refine ⟨a, ?_⟩
    rw [hu_eq, ← ha]
    have e : functionFieldMap ν (functionFieldMap fT a) = functionFieldMap h a := by
      rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
        Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hM.ν_comp_fT]
    exact congrArg (· * rationalFunctionsEquivFunctionField V
      (rootFunction b φ ρ : RationalFunctions V)) e
  · rintro ⟨a, rfl⟩
    refine (mem_stalk_eigensheaf_one_iff_ord_add_coeff_nonneg hωT gV _).2 ?_
    by_cases ha : a = 0
    · subst ha
      rw [map_zero, zero_mul]
      exact ⟨fun g => by rw [map_zero, mul_zero], Or.inl rfl⟩
    · have hne : functionFieldMap h a * rationalFunctionsEquivFunctionField V
          (rootFunction b φ ρ : RationalFunctions V) ≠ 0 :=
        mul_ne_zero ((_root_.map_ne_zero _).2 ha) hψu.ne_zero
      let uu : (RationalFunctions V)ˣ := Units.map
        (rationalFunctionsEquivFunctionField V).symm.toRingHom.toMonoidHom (Units.mk0 _ hne)
      have hu : rationalFunctionsEquivFunctionField V (uu : RationalFunctions V) =
          functionFieldMap h a * rationalFunctionsEquivFunctionField V
            (rootFunction b φ ρ : RationalFunctions V) := by
        simp [uu]
      obtain ⟨heig, hhor⟩ := hM.map_gV_eq_mul_and_ord_add_coeff_nonneg hf hφ hX hY hsplit hωT a uu hu
      rw [hu] at heig
      refine ⟨heig, Or.inr ?_⟩
      obtain ⟨U, hUne, hU⟩ := (IsSemistableRootModel.exists_coeff_nonneg_iff_forall_isHorizontal
        hωT hM uu).2 (fun Q hQ => by
          rw [DivisorWithCoeffs.coeff_add, MMP.Mori.coeff_principalDivisor]
          exact hhor Q hQ)
      refine ⟨U, hUne, fun Q hQ => ?_⟩
      have := hU Q hQ
      rw [DivisorWithCoeffs.coeff_add, MMP.Mori.coeff_principalDivisor,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
        hu] at this
      exact this

end MMP.Flips

end
