module
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.ModuliPart
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
public import MMP.AlgebraicGeometry.Singularities.Adjunction.SmoothDivisorResidueRestriction
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveNumber
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite

/-!
# Adjunction on a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` with form `Ω` (`K_X = div_X(Ω)`)
and data `(b, φ, D)`, so that `K_X + B + (1/b) div_X(φ) = f^*D`, and let
`(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of `f`, with root cover `π : X̃ → X`,
induced fibration `f_T : (X_T, B_{X_T}) → T` with data `(φ_T, D_T)`, discriminant `B_T` and
moduli part `M_T` (computed with `K_T = div_T(ω_T)`). Then
`K_{V/T} + B_V + div_V(ψ_V) = h^*(B_T + M_T)`,
where `K_{V/T}` is the relative canonical divisor, `B_V` the boundary and `ψ_V` the root function
of the model.

Indeed, pulling `K_X + B + (1/b) div_X(φ) = f^*D` back along `π ∘ ρ` and using
`(π ∘ ρ)^* φ = ψ_V^b` gives `div_V((π ∘ ρ)^* Ω) + B_V + div_V(ψ_V) = h^* α^* D = h^* D_T`, and
`D_T = K_T + B_T + M_T`.

## Main results

* `relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback`, in the
  namespace `Flips.IsSemistableRootModel`: the adjunction formula
  `K_{V/T} + B_V + div_V(ψ_V) = h^*(B_T + M_T)` on a semistable root model.

## Implementation notes

* The discriminant and the moduli part are formal sums over the prime divisors of `T`
  (functions `Mori.PrimeDivisor T → ℝ`). Their sum `B_T + M_T` is a `ℚ`-divisor, and it is
  `ℚ`-Cartier on the smooth `T`; the statement takes a `ℚ`-divisor `E` on `T` whose coefficients
  are those of `B_T + M_T`, together with its `ℚ`-Cartier property, and asserts the formula with
  `h^* E = Mori.QDivisor.pullback`.
* `K_{V/T} = Flips.relativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ π) h`,
  `B_V = Flips.crepantBoundary sX Ω B hB (ρ ≫ π)` and `ψ_V = Flips.rootFunction b φ ρ`,
  with `π` the morphism `Scheme.Hom.fromNormalization` of `Spec L ⟶ Spec k(X) ⟶ X` and `hB` the
  `ℚ`-Cartier property of `K_X + B` from `Flips.IsKltTrivialFibration`. Integral divisors are
  regarded as `ℚ`-divisors through `Mori.Divisor.toQDivisor`.
* The properties of `V`, `ρ`, `π ∘ ρ` and `h` (normality, integrality, dominance) and the
  irreducibility of `t^b - φ` that make these objects defined are instance arguments; they hold
  for every semistable root model of a klt-trivial fibration with normalized data. The
  Cartier property of `div_T(ω_T)` and the support condition for `h^* E` are hypotheses; they
  hold since `T` is smooth and `h` is dominant.
* Ambro works over `ℂ`; here `k` is any field.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- A dominant morphism from an integral scheme maps the generic point outside the support of
every `ℚ`-divisor. -/
private theorem notMem_supp_qDivisor {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (g : A ⟶ B) [IsDominant g] (C : QDivisor B) (Z : irreducibleComponents A) :
    g (componentGenericPoint A Z) ∉ C.supp := fun hZ => by
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  exact map_componentGenericPoint_notMem_supp_of_isDominant g (Finsupp.single E 1) Z
    (DivisorWithCoeffs.support_subset_supp
      (by rw [DivisorWithCoeffs.coeff_single_self]; exact one_ne_zero) hmem)

/-- A dominant morphism from an integral scheme maps the generic point outside the support of
every divisor. -/
private theorem notMem_supp_divisor {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (g : A ⟶ B) [IsDominant g] (C : Divisor B) (Z : irreducibleComponents A) :
    g (componentGenericPoint A Z) ∉ C.supp := by
  have := notMem_supp_qDivisor g (Divisor.toQDivisor C) Z
  rwa [Divisor.supp_toQDivisor] at this

/-- The pull-back predicate for `ℚ`-divisors only depends on the morphism. -/
private theorem qIsPullback_congr_hom {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f g : X ⟶ Y} (h : f = g) {B : QDivisor Y}
    {hf : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B.supp}
    {hg : ∀ W : irreducibleComponents X, g (componentGenericPoint X W) ∉ B.supp}
    {R : QDivisor X} (H : B.IsPullback f hf R) : B.IsPullback g hg R := by
  subst h
  exact H

/-- A rational multiple of a Cartier divisor is `ℚ`-Cartier. -/
private theorem isQCartier_qsmul_toQDivisor {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {H : Divisor X} (hH : H.IsCartier) (c : ℚ) : (c • Divisor.toQDivisor H).IsQCartier := by
  refine ⟨(c.den : ℤ), by exact_mod_cast c.den_ne_zero, c.num • H, ?_, hH.zsmul _⟩
  have hqc : (c.den : ℚ) * c = c.num := by rw [mul_comm]; exact Rat.mul_den_eq_num c
  ext E
  simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
    smul_eq_mul]
  rw [← hqc]
  push_cast
  ring

/-- **Pull-back of a rational multiple of a Cartier divisor**: `f^*(cB) = c f^*B` for `c ∈ ℚ`. -/
private theorem isPullback_smul_toQDivisor' {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace X] {f : X ⟶ Y} {B : Divisor Y}
    (hBc : B.IsCartier) {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback f hB B') (c : ℚ)
    (hcB : ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ (c • Divisor.toQDivisor B).supp) :
    (c • Divisor.toQDivisor B).IsPullback f hcB (c • Divisor.toQDivisor B') := by
  intro m hm D hD hDc
  have hm' : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hDB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp := fun Z hZ =>
    hcB Z (by rwa [QDivisor.supp_eq_of_toQDivisor_eq (by exact_mod_cast hm.ne') hD] at hZ)
  have hq : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have hqc : (c.den : ℚ) * c = c.num := by rw [mul_comm]; exact Rat.mul_den_eq_num c
  have hkey : (c.den : ℤ) • D = ((m : ℤ) * c.num) • B := by
    apply Divisor.toQDivisor_injective
    ext E
    have := congrArg (fun G : QDivisor Y => G.coeff E) hD
    simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      smul_eq_mul] at this ⊢
    rw [this]
    push_cast
    rw [← hqc]
    ring
  set D' := D.pullback hDc hDB
  have hD' : D.IsPullback f hDB D' := Divisor.isPullback_pullback hDc hDB
  have hqD : ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ ((c.den : ℤ) • D).supp := fun Z hZ => hDB Z (by
    rwa [← Divisor.supp_toQDivisor, map_zsmul, QDivisor.supp_zsmul (by exact_mod_cast hq),
      Divisor.supp_toQDivisor] at hZ)
  have hmB : ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ (((m : ℤ) * c.num) • B).supp := by
    rw [← hkey]
    exact hqD
  have hqDc : ((c.den : ℤ) • D).IsCartier := hDc.zsmul _
  have h1 := hD'.zsmul hDc (c.den : ℤ) hqD
  have h2 := (h.zsmul hBc ((m : ℤ) * c.num) hmB).of_eq hkey.symm (hB₂ := hqD)
  have heq := h1.eq hqDc h2
  refine ⟨D', ?_, hD'⟩
  ext E
  have := congrArg (fun G : Divisor X => (G.coeff E : ℚ)) heq
  simp only [DivisorWithCoeffs.coeff_smul, smul_eq_mul] at this
  simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
    smul_eq_mul]
  push_cast at this
  rw [← hqc] at this
  apply mul_left_cancel₀ hq
  rw [this]
  push_cast
  ring

private theorem cgp_eq_genericPoint {X : Scheme.{u}} [IsIntegral X] (Z : irreducibleComponents X) :
    componentGenericPoint X Z = genericPoint X := by
  have hZ : (Z.1 : Set X) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  have hgen : IsGenericPoint (componentGenericPoint X Z) Set.univ := by
    have := isGenericPoint_componentGenericPoint X Z
    rwa [hZ] at this
  exact hgen.eq (genericPoint_spec X)

/-- On an integral scheme, a germ at the generic point read as a rational function has, on every
component meeting the open, the germ at the component's generic point as its value. -/
private theorem rf_symm_germ {X : Scheme.{u}} [IsIntegral X]
    (U : X.Opens) (s : Γ(X, U))
    (h : genericPoint X ∈ U) (Z : irreducibleComponents X) (hZ : componentGenericPoint X Z ∈ U) :
    (rationalFunctionsEquivFunctionField X).symm (X.presheaf.germ U (genericPoint X) h s) Z =
      X.presheaf.germ U (componentGenericPoint X Z) hZ s := by
  have : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  have hd : Dense (U : Set X) := U.isOpen.dense ⟨_, h⟩
  let D : Stacks.Chow.DenseOpen X := ⟨U, hd⟩
  have key : (rationalFunctionsEquivFunctionField X).symm (X.presheaf.germ U (genericPoint X) h s)
      = (Stacks.Chow.rationalFunctionsEquivStalks X).1 (Stacks.Chow.ofSection X D s) := by
    rw [RingEquiv.symm_apply_eq, ← (Stacks.Chow.rationalFunctionsEquivFunctionField X).2 D s h]
    change _ = (Stacks.Chow.rationalFunctionsEquivFunctionField X).1
      ((Stacks.Chow.rationalFunctionsEquivStalks X).1.symm _)
    rw [RingEquiv.symm_apply_apply]
  rw [key]
  exact (Stacks.Chow.rationalFunctionsEquivStalks X).2 D s Z hZ

private theorem rf_eq_stalkSpecializes {X : Scheme.{u}}
    [IsIntegral X]
    (Z : irreducibleComponents X) (u : RationalFunctions X) :
    rationalFunctionsEquivFunctionField X u = (X.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes (Set.mem_univ (componentGenericPoint X Z)))).hom
        (u Z) := by
  set e := rationalFunctionsEquivFunctionField X
  obtain ⟨U, hx, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) (e u)
  have hZ : componentGenericPoint X Z ∈ U := (cgp_eq_genericPoint Z) ▸ hx
  have h1 : u Z = X.presheaf.germ U (componentGenericPoint X Z) hZ s := by
    rw [← rf_symm_germ U s hx Z hZ, hs, RingEquiv.symm_apply_apply]
  rw [h1, TopCat.Presheaf.germ_stalkSpecializes_apply, hs]

/-- The pull-back of a rational function along a dominant morphism of integral schemes is its
image under the extension of function fields. -/
private theorem rf_pullbackRationalFunction {S X : Scheme.{u}}
    [IsIntegral S] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian S] [IsNormal S] (π : S ⟶ X) [IsDominant π] (ψ : (RationalFunctions X)ˣ)
    (hψ' : ∀ Z, π (componentGenericPoint S Z) ∉ (principalDivisor ψ).supp) :
    rationalFunctionsEquivFunctionField S (pullbackRationalFunction π ψ hψ') =
      functionFieldMap π (rationalFunctionsEquivFunctionField X ψ) := by
  set Z : irreducibleComponents S := pointComponent (genericPoint S)
  rw [rf_eq_stalkSpecializes Z]
  obtain ⟨a, ha⟩ := (Divisor.isLocalEquation_principalDivisor ψ ⊤).exists_unit_stalk trivial
    (hψ' Z) (mem_pointComponent _)
  have hval : (pullbackRationalFunction π ψ hψ' : RationalFunctions S) Z =
      π.stalkMap (componentGenericPoint S Z) a :=
    congrArg Units.val (pullbackComponent_eq hψ' (Divisor.isLocalEquation_principalDivisor ψ ⊤)
      (Z := Z) trivial (mem_pointComponent _) a ha)
  rw [hval, ← CommRingCat.comp_apply, ← Scheme.Hom.stalkSpecializes_stalkMap,
    CommRingCat.comp_apply]
  set ZX := pointComponent (π (componentGenericPoint S Z))
  rw [rf_eq_stalkSpecializes ZX, ← ha]
  simp only [functionFieldMap, TopCat.Presheaf.stalkCongr_hom, CommRingCat.comp_apply]
  congr 1
  simp only [stalkToRationalFunctions, ← CommRingCat.comp_apply,
    TopCat.Presheaf.stalkSpecializes_comp]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

/-- The extension of function fields of `Spec L ⟶ Z` is the structure map
`k(Z) → L → k(Spec L)`. -/
private theorem functionFieldMap_specField {Z : Scheme.{u}} [IsIntegral Z]
    (L : Type u) [Field L] [Algebra Z.functionField L] [hL : IsDomain (CommRingCat.of L)]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z))]
    (a : Z.functionField) :
    letI : Algebra (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
    functionFieldMap (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z)) a =
    algebraMap (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField
      (algebraMap Z.functionField L a) := by
  letI : Algebra (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
  set j := Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z) with hj
  have h1 := functionFieldMap_fromSpecStalk j
  have hfs : (Spec (CommRingCat.of L)).fromSpecStalk (genericPoint (Spec (CommRingCat.of L))) =
      Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of L)
        (Spec (CommRingCat.of L)).functionField)) := Spec.fromSpecStalk_eq' _ _
  set θ : Z.functionField →+* (Spec (CommRingCat.of L)).functionField :=
    (algebraMap (CommRingCat.of L) (Spec (CommRingCat.of L)).functionField).comp
      (algebraMap Z.functionField L) with hθ
  have key : Spec.map (CommRingCat.ofHom (functionFieldMap j)) ≫
      Z.fromSpecStalk (genericPoint Z) =
      Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) := by
    rw [h1, hfs, hj, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [cancel_mono] at key
  have h2 := Spec.map_injective key
  have h3 := congrArg (fun g => g.hom a) h2
  exact h3

/-- A field homomorphism out of a finite extension `L` of `K` into a field `M` that agrees with a
bijection `c : L → M` on `K` is surjective, by comparing dimensions. -/
private theorem surjective_of_finiteDimensional {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [FiniteDimensional K L] (θ : K →+* M) (ι' c : L →+* M)
    (hι' : ∀ a, ι' (algebraMap K L a) = θ a) (hc : ∀ a, c (algebraMap K L a) = θ a)
    (hcb : Function.Bijective c) : Function.Surjective ι' := by
  letI : Algebra K M := θ.toAlgebra
  have hsmul : ∀ (f : L →+* M), (∀ a, f (algebraMap K L a) = θ a) →
      ∀ (a : K) (x : L), f (a • x) = a • f x := fun f hf a x => by
    rw [Algebra.smul_def, map_mul, hf, Algebra.smul_def]; rfl
  let ιl : L →ₗ[K] M :=
    { toFun := ι', map_add' := map_add ι', map_smul' := hsmul ι' hι' }
  let cl : L →ₗ[K] M :=
    { toFun := c, map_add' := map_add c, map_smul' := hsmul c hc }
  let e : L ≃ₗ[K] M := LinearEquiv.ofBijective cl hcb
  haveI : FiniteDimensional K M := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K L = Module.finrank K M := e.finrank_eq
  have hinj : Function.Injective ιl := ι'.injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj

/-- The function field of the root cover is `k(X)[t]/(p)`, compatibly with `π^*`. -/
private theorem exists_ringEquiv_normalization_adjoinRoot {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX]
    (p : X.functionField[X]) [Fact (Irreducible p)]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization] :
    ∃ Φ : (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).normalization.functionField ≃+* AdjoinRoot p,
      ∀ a : X.functionField, Φ (functionFieldMap (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AdjoinRoot p))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization a) =
        algebraMap X.functionField (AdjoinRoot p) a := by
  obtain ⟨ι, hι⟩ := (isFinite_surjective_isNormal_normalization_adjoinRoot sX p).2.2.2
  refine ⟨ι, fun a => ?_⟩
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.germ_exist X.presheaf
    (show X.presheaf.stalk (genericPoint X) from a)
  have hηπ : π (genericPoint _) = genericPoint X := map_genericPoint_of_isDominant π
  have hU' : genericPoint (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).normalization ∈ π ⁻¹ᵁ U := by
    show π _ ∈ U
    rw [hηπ]; exact hx
  haveI : Nonempty U := ⟨⟨_, hx⟩⟩
  haveI : Nonempty (π ⁻¹ᵁ U) := ⟨⟨_, hU'⟩⟩
  have h1 := AlgebraicGeometry.functionFieldMap_germToFunctionField_app π s
  change functionFieldMap π (X.presheaf.germ U _ hx s) = _ at h1
  change ι (functionFieldMap π (X.presheaf.germ U _ hx s)) = _
  rw [h1]
  exact hι.map_germ U hx hU' s

/-- The compatibility `k(X) → k(X̃) → k(Spec L)` is the structure map `k(X) → L → k(Spec L)`. -/
private theorem functionFieldMap_toNormalization_fromNormalization {X : Scheme.{u}} [IsIntegral X]
    (p : X.functionField[X]) [Fact (Irreducible p)]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization]
    (hL : IsDomain (CommRingCat.of (AdjoinRoot p))) (a : X.functionField) :
    letI : Algebra (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
    functionFieldMap (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).toNormalization
      (functionFieldMap (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization a) =
      algebraMap (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField
        (algebraMap X.functionField (AdjoinRoot p) a) := by
  letI : Algebra (CommRingCat.of (AdjoinRoot p)) (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X) with hj
  have hcomp : j.toNormalization ≫ j.fromNormalization = j := j.toNormalization_fromNormalization
  haveI : IsDominant j := by rw [← hcomp]; infer_instance
  rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply j.toNormalization
    j.fromNormalization a, Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hcomp a]
  exact functionFieldMap_specField (AdjoinRoot p) a

/-- The map of function fields of `Spec L ⟶ X̃` is surjective. -/
private theorem surjective_functionFieldMap_toNormalization {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX]
    (p : X.functionField[X]) [Fact (Irreducible p)]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization] :
    Function.Surjective (functionFieldMap (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot p))) ≫
        X.fromSpecStalk (genericPoint X)).toNormalization) := by
  obtain ⟨Φ, hΦ⟩ := exists_ringEquiv_normalization_adjoinRoot sX p
  have hp0 : p ≠ 0 := (Fact.out : Irreducible p).ne_zero
  haveI : FiniteDimensional X.functionField (AdjoinRoot p) := (AdjoinRoot.powerBasis hp0).finite
  haveI hL : IsDomain (CommRingCat.of (AdjoinRoot p)) := inferInstanceAs (IsDomain (AdjoinRoot p))
  letI : Algebra (CommRingCat.of (AdjoinRoot p)) (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
      X.fromSpecStalk (genericPoint X) with hj
  have hcomp : j.toNormalization ≫ j.fromNormalization = j := j.toNormalization_fromNormalization
  haveI : IsDominant j := by rw [← hcomp]; infer_instance
  have hc : Function.Bijective
      (algebraMap (CommRingCat.of (AdjoinRoot p)) (Spec (CommRingCat.of (AdjoinRoot p))).functionField) := by
    refine ⟨RingHom.injective _, ?_⟩
    haveI : IsFractionRing (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of (AdjoinRoot p)) hL
    exact (IsFractionRing.surjective_iff_isField (R := CommRingCat.of (AdjoinRoot p))
      (K := (Spec (CommRingCat.of (AdjoinRoot p))).functionField)).mpr (Field.toIsField (AdjoinRoot p))
  have hθ : ∀ a : X.functionField, functionFieldMap j.toNormalization
      (functionFieldMap j.fromNormalization a) =
      algebraMap (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField
        (algebraMap X.functionField (AdjoinRoot p) a) := fun a =>
    functionFieldMap_toNormalization_fromNormalization p hL a
  have hsurj := surjective_of_finiteDimensional (K := X.functionField) (L := AdjoinRoot p)
    ((algebraMap (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField).comp
      (algebraMap X.functionField (AdjoinRoot p)))
    ((functionFieldMap j.toNormalization).comp Φ.symm.toRingHom)
    (algebraMap (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField)
    (fun a => by
      have h1 : Φ.symm (algebraMap X.functionField (AdjoinRoot p) a) =
          functionFieldMap j.fromNormalization a := by
        rw [RingEquiv.symm_apply_eq]; exact (hΦ a).symm
      change functionFieldMap j.toNormalization
        (Φ.symm (algebraMap X.functionField (AdjoinRoot p) a)) = _
      rw [h1, hθ a]; rfl)
    (fun a => rfl) hc
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨Φ.symm x, hx⟩

/-- The canonical morphism `Spec k(X)[t]/(p) ⟶ X`. -/
private noncomputable abbrev rcMap (X : Scheme.{u}) [IsIntegral X] (p : X.functionField[X]) :
    Spec (CommRingCat.of (AdjoinRoot p)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot p))) ≫
    X.fromSpecStalk (genericPoint X)

private theorem invFun_units_spec {F G : Type*} [Field F] [Field G] (ι : F →+* G) (ψ : Gˣ)
    (hex : ∃ y : F, ι y = ψ.val) :
    Units.map ι.toMonoidHom (Function.invFun (Units.map ι.toMonoidHom) ψ) = ψ := by
  obtain ⟨y, hy⟩ := hex
  have hy0 : y ≠ 0 := fun h => ψ.ne_zero (by rw [← hy, h, map_zero])
  exact Function.invFun_eq (f := Units.map ι.toMonoidHom) ⟨Units.mk0 y hy0, Units.ext hy⟩

private theorem rootFunction_pow_core {X : Scheme.{u}} [IsIntegral X]
    (p : X.functionField[X]) [Fact (Irreducible p)]
    [IsIntegral (rcMap X p).normalization] [IsDominant (rcMap X p).fromNormalization]
    (hL : IsDomain (CommRingCat.of (AdjoinRoot p))) (a : X.functionField) (b : ℕ)
    (hpow : AdjoinRoot.root p ^ b = algebraMap X.functionField (AdjoinRoot p) a)
    {V : Scheme.{u}} [IsIntegral V] (ρ : V ⟶ (rcMap X p).normalization) [IsDominant ρ]
    (ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionFieldˣ)
    (ψX : (rcMap X p).normalization.functionFieldˣ)
    (hψ : (ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionField) =
        @algebraMap (CommRingCat.of (AdjoinRoot p))
          (Spec (CommRingCat.of (AdjoinRoot p))).functionField _ _
          (@AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL) (AdjoinRoot.root p))
    (hspec : Units.map (functionFieldMap (rcMap X p).toNormalization).toMonoidHom ψX = ψ) :
    (rationalFunctionsEquivFunctionField V
      ((Units.map (rationalFunctionsEquivFunctionField V).symm.toMonoidHom
        (Units.map (functionFieldMap ρ).toMonoidHom ψX) : (RationalFunctions V)ˣ) :
          RationalFunctions V)) ^ b =
      functionFieldMap ρ (functionFieldMap (rcMap X p).fromNormalization a) := by
  have key : (ψX : (rcMap X p).normalization.functionField) ^ b =
      functionFieldMap (rcMap X p).fromNormalization a := by
    apply (functionFieldMap (rcMap X p).toNormalization).injective
    have h1 : functionFieldMap (rcMap X p).toNormalization ψX.val = ψ.val := congrArg Units.val hspec
    have h2 := functionFieldMap_toNormalization_fromNormalization p hL a
    letI : Algebra (CommRingCat.of (AdjoinRoot p))
        (Spec (CommRingCat.of (AdjoinRoot p))).functionField :=
      @AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec _ hL
    have hψ' : (ψ : (Spec (CommRingCat.of (AdjoinRoot p))).functionField) =
        algebraMap (CommRingCat.of (AdjoinRoot p))
          (Spec (CommRingCat.of (AdjoinRoot p))).functionField (AdjoinRoot.root p) := hψ
    rw [map_pow, h1, hψ', ← map_pow, hpow]
    exact h2.symm
  have h3 : ((rationalFunctionsEquivFunctionField V)
      ((Units.map (rationalFunctionsEquivFunctionField V).symm.toMonoidHom
        (Units.map (functionFieldMap ρ).toMonoidHom ψX) : (RationalFunctions V)ˣ) :
          RationalFunctions V)) = functionFieldMap ρ ψX.val := by
    simp
  rw [h3, ← map_pow, key]

/-- The `b`-th power of the root function, read in the function field of `V`. -/
private theorem rootFunction_pow_eq {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ] :
    (rationalFunctionsEquivFunctionField V
      ((rootFunction b φ ρ : (RationalFunctions V)ˣ) : RationalFunctions V)) ^ b =
      functionFieldMap ρ (functionFieldMap (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization
        (rationalFunctionsEquivFunctionField X φ)) := by
  have hsurj := surjective_functionFieldMap_toNormalization sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))
  have hL : IsDomain (CommRingCat.of (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ)))) := inferInstanceAs (IsDomain (AdjoinRoot _))
  have hpow : AdjoinRoot.root (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)) ^ b =
      algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))) (rationalFunctionsEquivFunctionField X φ) := by
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))
    simpa [sub_eq_zero] using this
  unfold rootFunction
  exact rootFunction_pow_core _ hL _ b hpow ρ _ _ rfl (invFun_units_spec _ _ (hsurj _))

/-- A morphism whose composite with a dominant... is dominant. -/
private theorem isDominant_of_comp_right {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant (f ≫ g)] : IsDominant g :=
  ⟨(IsDominant.denseRange (f := f ≫ g)).mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩)⟩

/-- **Pull-back of `φ` is `ψ_V^b`.** The pull-back of `φ` along `ρ ≫ π` is the `b`-th power of the
root function. -/
private theorem pullbackRationalFunction_eq_rootFunction_pow {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)] :
    pullbackRationalFunction (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) φ
        (fun Z => notMem_supp_divisor _ (principalDivisor φ) Z) = rootFunction b φ ρ ^ b := by
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization :=
    IsDominant.of_comp ρ _
  apply Units.ext
  apply (rationalFunctionsEquivFunctionField V).injective
  rw [rf_pullbackRationalFunction, Units.val_pow_eq_pow_val, map_pow,
    rootFunction_pow_eq sX b φ ρ,
    Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]

/-- The divisor-level core of the adjunction formula: if `D` pulls back to `G + (1/b) div φ` along
`f`, and to `E + K` along `α`, with `p ≫ f = h ≫ α`, and `p^* φ = ψ^b`, then
`p^* G + div ψ = h^* E + h^* K`. -/
private theorem pullback_add_principal_eq {X Y T V : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] (h : V ⟶ T) [IsDominant h] (f : X ⟶ Y) [IsDominant f]
    (α : T ⟶ Y) (hcomm : p ≫ f = h ≫ α)
    (G : QDivisor X) (hG : G.IsQCartier) (φ : (RationalFunctions X)ˣ) (b : ℕ) (hb : 0 < b)
    (D : QDivisor Y) (hDc : D.IsQCartier) (E : QDivisor T) (K : Divisor T) (hK : K.IsCartier)
    (hEq : E.IsQCartier) (hEs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp)
    (hDf : ∃ hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp,
      D.IsPullback f hD (G + ((b : ℚ)⁻¹) • Divisor.toQDivisor (principalDivisor φ)))
    (hDα : ∃ hD : ∀ Z : irreducibleComponents T, α (componentGenericPoint T Z) ∉ D.supp,
      D.IsPullback α hD (E + Divisor.toQDivisor K))
    (ψ : (RationalFunctions V)ˣ)
    (hψ : pullbackRationalFunction p φ
        (fun Z => notMem_supp_divisor p (principalDivisor φ) Z) = ψ ^ b) :
    G.pullback (f := p) hG (fun Z => notMem_supp_qDivisor p G Z) +
        Divisor.toQDivisor (principalDivisor ψ) =
      E.pullback (f := h) hEq hEs +
        Divisor.toQDivisor (K.pullback (f := h) hK (fun Z => notMem_supp_divisor h K Z)) := by
  classical
  have hφp : ∀ Z : irreducibleComponents V,
      p (componentGenericPoint V Z) ∉ (principalDivisor φ).supp :=
    fun Z => notMem_supp_divisor p (principalDivisor φ) Z
  have hKs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ K.supp :=
    fun Z => notMem_supp_divisor h K Z
  set c : ℚ := ((b : ℚ)⁻¹) with hc
  set φp := pullbackRationalFunction p φ hφp with hφpdef
  have hprinc : (principalDivisor φ).IsPullback p hφp (principalDivisor φp) :=
    Divisor.isPullback_principalDivisor φ hφp
  have hprincQ := isPullback_smul_toQDivisor' (Divisor.isCartier_principalDivisor φ) hprinc c
    (fun Z => notMem_supp_qDivisor p _ Z)
  have hcCart : (c • Divisor.toQDivisor (principalDivisor φ)).IsQCartier :=
    isQCartier_qsmul_toQDivisor (Divisor.isCartier_principalDivisor φ) c
  have hGp := QDivisor.isPullback_pullback (f := p) hG (fun Z => notMem_supp_qDivisor p G Z)
  have hP1 := QDivisor.IsPullback.add hG hcCart hGp hprincQ
    (fun Z => notMem_supp_qDivisor p _ Z)
  obtain ⟨hD, hDpb⟩ := hDf
  have hR := QDivisor.IsPullback.comp hDpb hP1 (fun Z => notMem_supp_qDivisor (p ≫ f) D Z)
  obtain ⟨hDα', hDαpb⟩ := hDα
  have hEp := QDivisor.isPullback_pullback (f := h) hEq hEs
  have hKp := QDivisor.isPullback_toQDivisor (f := h) hK (hB := hKs)
    (fun Z => notMem_supp_qDivisor h _ Z) (Divisor.isPullback_pullback hK hKs)
  have hsum := QDivisor.IsPullback.add hEq (QDivisor.isQCartier_toQDivisor hK) hEp hKp
    (fun Z => notMem_supp_qDivisor h _ Z)
  have hS := QDivisor.IsPullback.comp hDαpb hsum
    (fun Z => by rw [← hcomm]; exact notMem_supp_qDivisor (p ≫ f) D Z)
  have hS' := qIsPullback_congr_hom hcomm.symm hS
    (hg := fun Z => notMem_supp_qDivisor (p ≫ f) D Z)
  have huniq := (hDc.existsUnique_isPullback (fun Z => notMem_supp_qDivisor (p ≫ f) D Z)).unique
    hR hS'
  have hpow : c • Divisor.toQDivisor (principalDivisor φp) = Divisor.toQDivisor (principalDivisor ψ) := by
    rw [hψ]
    ext P
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, coeff_principalDivisor,
      PrimeDivisor.ord_pow, smul_eq_mul, hc, nsmul_eq_mul]
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    field_simp
  rw [← hpow]
  exact huniq

/-- **Adjunction on a semistable root model.** Let `f : (X, B) → Y` be a klt-trivial fibration
with form `Ω` and data `(b, φ, D)`, and `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root
model of `f`, with root cover `π : X̃ ⟶ X`, induced fibration `f_T : (X_T, B_{X_T}) → T` with
data `(φ_T, D_T)`, discriminant `B_T` and moduli part `M_T` (with `K_T = div_T(ω_T)`). If `E` is
a `ℚ`-Cartier `ℚ`-divisor on `T` with the coefficients of `B_T + M_T`, then
`K_{V/T} + B_V + div_V(ψ_V) = h^* E`, where `K_{V/T}` is the relative canonical divisor, `B_V`
the boundary and `ψ_V` the root function of the model. -/
@[mmp "lem_msp_model_adjunction"]
public theorem IsSemistableRootModel.relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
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
    (hωT : (divisorOfForm ωT).IsCartier) (E : QDivisor T)
    (hE : ∀ P : Mori.PrimeDivisor T, ((E.coeff P : ℚ) : ℝ) =
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P +
        moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
          (divisorOfForm ωT) P)
    (hEq : E.IsQCartier)
    (hEs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp) :
    Divisor.toQDivisor (relativeCanonicalDivisor sX Ω ωT hωT
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) h) +
      crepantBoundary sX Ω B hK.2.2.2.2.2.1
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) +
      Divisor.toQDivisor (principalDivisor (rootFunction b φ ρ)) =
      E.pullback (f := h) hEq hEs := by
  classical
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
    (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  have hcomm : (ρ ≫ π) ≫ f = h ≫ α := by rw [Category.assoc]; exact hM.ρ_comp
  obtain ⟨hD, hDpb⟩ := hK.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hDα, hDTpb⟩ := hM.isInducedFibration
  have hDTE : DT = E + Divisor.toQDivisor (divisorOfForm ωT) := by
    ext P
    have h1 := hE P
    simp only [moduliPart, Pi.sub_apply] at h1
    have e1 : (QDivisor.toRDivisor DT) P = ((DT.coeff P : ℚ) : ℝ) := rfl
    have e2 : (Divisor.toRDivisor (divisorOfForm ωT)) P =
      (((divisorOfForm ωT).coeff P : ℤ) : ℝ) := rfl
    rw [e1, e2] at h1
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    have h2 : ((DT.coeff P : ℚ) : ℝ) = ((E.coeff P + ((divisorOfForm ωT).coeff P : ℚ) : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  haveI : AlgebraicGeometry.IsVariety k sX := hK.2.1.1
  have hψ : pullbackRationalFunction (ρ ≫ π) φ
      (fun Z => notMem_supp_divisor (ρ ≫ π) (principalDivisor φ) Z) = rootFunction b φ ρ ^ b :=
    pullbackRationalFunction_eq_rootFunction_pow sX b φ ρ
  have hA := pullback_add_principal_eq (ρ ≫ π) h f α hcomm
    (Divisor.toQDivisor (divisorOfForm Ω) + B) hK.2.2.2.2.2.1 φ b hK.2.2.2.2.2.2.1 D hK.2.2.2.2.2.2.2.1 E
    (divisorOfForm ωT) hωT hEq hEs ⟨hD, hDpb⟩ ⟨hDα, hDTE ▸ hDTpb⟩ (rootFunction b φ ρ) hψ
  unfold relativeCanonicalDivisor crepantBoundary
  rw [map_sub]
  calc _ = ((Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := ρ ≫ π) hK.2.2.2.2.2.1
          (fun Z => notMem_supp_qDivisor (ρ ≫ π) _ Z) +
        Divisor.toQDivisor (principalDivisor (rootFunction b φ ρ))) -
        Divisor.toQDivisor ((divisorOfForm ωT).pullback (f := h) hωT
          (fun Z => notMem_supp_divisor h _ Z)) := by abel
    _ = _ := by rw [hA]; abel

end MMP.Flips
