module

public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.GenericFibre.CartierSheaf
public import MMP.AlgebraicGeometry.GenericFibre.Principal
public import MMP.AlgebraicGeometry.Divisor.TrivialSheafPrincipal
public import MMP.AlgebraicGeometry.Modules.InvertibleSubsingleton

/-!
# `ℝ`-linear equivalence over the base restricts to the generic fibre

Let `π : X ⟶ U` be a morphism from a normal scheme `X` to an irreducible scheme `U` with generic
point `η`, and let `j : X_η ⟶ X` be the generic fibre `X_η = X ×_U Spec κ(η)`. If two
`ℝ`-divisors satisfy `D ∼_{ℝ,U} D'`, then their restrictions to the generic fibre are
`ℝ`-linearly equivalent: `j^♮ D - j^♮ D' = ∑ᵢ tᵢ div_{X_η}(ψᵢ)` for finitely many real numbers
`tᵢ` and rational functions `ψᵢ` on `X_η`.

Indeed, write `D - D' = ∑ᵢ rᵢ div(φᵢ) + ∑ₗ sₗ Lₗ` with `𝒪_X(Lₗ) ≅ π^* 𝒩ₗ`. Restriction is
`ℝ`-linear and sends `div_X(φ)` to `div_{X_η}(φ)`. Each `j^♮ Lₗ` is Cartier with
`𝒪_{X_η}(j^♮ Lₗ) ≅ j^* π^* 𝒩ₗ`, the pull-back of an invertible module on `Spec κ(η)`, hence
trivial; a Cartier divisor with trivial sheaf on a normal integral scheme is principal.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.exists_restrictAlong_fiberι_sub_eq_sum`:
  `D ∼_{ℝ,U} D'` implies `j^♮ D - j^♮ D' = ∑ᵢ tᵢ div_{X_η}(ψᵢ)`.

## Implementation notes

[BCHM] states the result for a dominant projective morphism from a normal complex variety to a
complex variety. Projectivity and the base field `ℂ` play no role. The generic fibre is
`π.fiber (genericPoint U)` with its projection `π.fiberι (genericPoint U)`. The properties of the
generic fibre that the restriction `j^♮` and the principal divisors on `X_η` need (Noetherian,
normal, irreducible, and `j` dominant) are taken as instance arguments; for a normal variety `X`
and a dominant `π` they hold. In [BCHM] the `ψᵢ` lie in `ℂ(X)^×`; here they are units of the
rational functions of `X_η`, which is the same field since `X_η` and `X` share their generic point
and its local ring.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

section lin

variable {X F : Scheme.{u}} [IsNoetherian F] [IrreducibleSpace F] (j : F ⟶ X) [IsDominant j]

open scoped Classical in
private theorem coeff_restrictAlong' {R : Type*} [Zero R] (D : DivisorWithCoeffs R X)
    (Q : PrimeDivisor F) :
    (D.restrictAlong j).coeff Q =
      if hQ : Order.coheight (j Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add' (D D' : RDivisor X) :
    (D + D').restrictAlong j = D.restrictAlong j + D'.restrictAlong j := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong', coeff_restrictAlong',
    coeff_restrictAlong']
  split_ifs <;> simp

private theorem restrictAlong_smul' (r : ℝ) (D : RDivisor X) :
    (r • D).restrictAlong j = r • D.restrictAlong j := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong', coeff_restrictAlong']
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor' (L : Divisor X) :
    (Divisor.toRDivisor L).restrictAlong j = Divisor.toRDivisor (L.restrictAlong j) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong', coeff_restrictAlong']
  split_ifs <;> simp

/-- Restriction along `j` as an `ℝ`-linear map. -/
private noncomputable def restrictLin : RDivisor X →ₗ[ℝ] RDivisor F where
  toFun D := D.restrictAlong j
  map_add' := restrictAlong_add' j
  map_smul' := restrictAlong_smul' j

end lin

/-- The `ℝ`-linear bookkeeping: if restriction sends every principal divisor and every Cartier
divisor with divisorial sheaf pulled back from the base to a principal divisor, then
`D ∼_{ℝ,U} D'` restricts to an `ℝ`-linear relation by principal divisors. -/
private theorem exists_restrict_sub_eq_sum_of_local
    {X U F : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsNoetherian F] [IsNormal F] [IrreducibleSpace F] (j : F ⟶ X) [IsDominant j] {π : X ⟶ U}
    (hP : ∀ φ : (RationalFunctions X)ˣ, ∃ ψ : (RationalFunctions F)ˣ,
      (principalDivisor φ).restrictAlong j = principalDivisor ψ)
    (hL : ∀ L : Divisor X, L.IsCartier → (∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty (L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) →
      ∃ ψ : (RationalFunctions F)ˣ, L.restrictAlong j = principalDivisor ψ)
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → (RationalFunctions F)ˣ),
      D.restrictAlong j - D'.restrictAlong j =
        ∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
  obtain ⟨k, l, r, φ, s, L, hLc, hD⟩ := h
  choose ψ₁ hψ₁ using fun i => hP (φ i)
  choose ψ₂ hψ₂ using fun i => hL (L i) (hLc i).1 (hLc i).2
  refine ⟨k + l, Fin.append r s, Fin.append ψ₁ ψ₂, ?_⟩
  have key : D.restrictAlong j - D'.restrictAlong j = restrictLin j (D - D') :=
    (map_sub (restrictLin j) D D').symm
  rw [key, hD, map_add, map_sum, map_sum, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [restrictLin, restrictAlong_smul', restrictAlong_toRDivisor', hψ₁, Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [restrictLin, restrictAlong_smul', restrictAlong_toRDivisor', hψ₂, Fin.append_right]

private theorem irreducibleSpace_of_isDominant'' {A B : Scheme.{u}} (f : A ⟶ B) [IsDominant f]
    [IrreducibleSpace A] : IrreducibleSpace B := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ A).image _ f.continuous.continuousOn
  have := h.closure
  rwa [f.denseRange.closure_range] at this

/-- Over an integral base, a Cartier divisor whose divisorial sheaf is pulled back from an
invertible module on the base restricts to a principal divisor on the generic fibre: the
pull-back of the module to `Spec κ(η)` is trivial. -/
private theorem exists_restrictAlong_eq_principalDivisor
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral U] (π : X ⟶ U)
    [IsNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Divisor X} (hL : L.IsCartier) (𝒩 : U.Modules)
    (h𝒩 : Stacks.Ample.IsInvertibleModule U 𝒩)
    (e : L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩) :
    ∃ ψ : (RationalFunctions (π.fiber (genericPoint U)))ˣ,
      L.restrictAlong (π.fiberι (genericPoint U)) = principalDivisor ψ := by
  classical
  haveI : IrreducibleSpace X := irreducibleSpace_of_isDominant'' (π.fiberι (genericPoint U))
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨e₂⟩ := Divisor.IsCartier.nonempty_divisorialSheaf_restrictAlong_fiberι_iso π hL
  set η := genericPoint U
  set j := π.fiberι η
  set g := π.fiberToSpecResidueField η
  set s := U.fromSpecResidueField η
  haveI : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback s).obj 𝒩) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj s 𝒩
  obtain ⟨eN⟩ := Scheme.Modules.nonempty_iso_unit_of_subsingleton
    ((Scheme.Modules.pullback s).obj 𝒩) (⟨⊥, inferInstance⟩ : PrimeSpectrum (U.residueField η))
    inferInstance
  have hcomm : j ≫ π = g ≫ s := Limits.pullback.condition
  have e₃ : (Scheme.Modules.pullback j).obj L.divisorialSheaf ≅
      SheafOfModules.unit (π.fiber η).ringCatSheaf :=
    (Scheme.Modules.pullback j).mapIso e ≪≫ ((Scheme.Modules.pullbackComp j π).app 𝒩) ≪≫
      ((Scheme.Modules.pullbackCongr hcomm).app 𝒩) ≪≫
      ((Scheme.Modules.pullbackComp g s).app 𝒩).symm ≪≫ (Scheme.Modules.pullback g).mapIso eN ≪≫
      Scheme.Modules.pullbackUnitIso g
  exact Divisor.exists_eq_principalDivisor_of_divisorialSheaf_iso _ (e₂ ≪≫ e₃)

/-- If `D ∼_{ℝ,U} D'` along `π : X ⟶ U` with `U` integral, then the restrictions of `D` and `D'` to
the generic fibre are `ℝ`-linearly equivalent. -/
private theorem exists_restrictAlong_fiberι_sub_eq_sum_of_isIntegral
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral U] {π : X ⟶ U}
    [IsNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → (RationalFunctions (π.fiber (genericPoint U)))ˣ),
      D.restrictAlong (π.fiberι (genericPoint U)) -
          D'.restrictAlong (π.fiberι (genericPoint U)) =
        ∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
  classical
  haveI : IrreducibleSpace X := irreducibleSpace_of_isDominant'' (π.fiberι (genericPoint U))
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsNoetherian X := {}
  refine exists_restrict_sub_eq_sum_of_local (π.fiberι (genericPoint U))
    (fun φ => ⟨_, restrictAlong_fiberι_principalDivisor π φ⟩) ?_ h
  rintro L hLc ⟨𝒩, h𝒩, ⟨e⟩⟩
  exact exists_restrictAlong_eq_principalDivisor π hLc 𝒩 h𝒩 e

private theorem coeff_restrictAlong_congr {X F F' : Scheme.{u}} [IsNoetherian F]
    [IrreducibleSpace F] [IsNoetherian F'] [IrreducibleSpace F'] (j : F ⟶ X) [IsDominant j]
    (j' : F' ⟶ X) [IsDominant j'] {R : Type*} [Zero R] (D : DivisorWithCoeffs R X)
    {Q : PrimeDivisor F} {Q' : PrimeDivisor F'} (h : j Q.genericPoint = j' Q'.genericPoint) :
    (D.restrictAlong j).coeff Q = (D.restrictAlong j').coeff Q' := by
  rw [coeff_restrictAlong', coeff_restrictAlong']
  simp only [h]

/-- Transport of an `ℝ`-linear relation by principal divisors along an isomorphism of the
restricting schemes. -/
private theorem exists_sub_eq_sum_of_iso {X F F' : Scheme.{u}}
    [IsIntegral F] [IsNoetherian F] [IsNormal F] [IsIntegral F'] [IsNoetherian F'] [IsNormal F']
    (e : F ≅ F') (j : F ⟶ X) (j' : F' ⟶ X) [IsDominant j] [IsDominant j']
    (hj : e.hom ≫ j' = j) {D D' : RDivisor X} {k : ℕ} {t : Fin k → ℝ}
    {ψ' : Fin k → (RationalFunctions F')ˣ}
    (h : D.restrictAlong j' - D'.restrictAlong j' =
      ∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ' i))) :
    ∃ ψ : Fin k → (RationalFunctions F)ˣ, D.restrictAlong j - D'.restrictAlong j =
      ∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
  classical
  haveI : IsDominant e.hom := inferInstance
  let ε : (RationalFunctions F')ˣ →* (RationalFunctions F)ˣ := Units.map
    ((rationalFunctionsEquivFunctionField F).symm.toRingHom.comp
      ((functionFieldMap e.hom).comp
        (rationalFunctionsEquivFunctionField F').toRingHom)).toMonoidHom
  have hcoh : ∀ x : F, Order.coheight (e.hom x) = Order.coheight x := by
    intro x
    let h : F ≃ₜ F' := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
    let o : F ≃o F' :=
      { toEquiv := h.toEquiv
        map_rel_iff' := by
          intro a b
          simp only [Scheme.le_iff_specializes]
          exact h.isInducing.specializes_iff }
    exact Order.coheight_orderIso o x
  have hord : ∀ (Q : PrimeDivisor F) (Q' : PrimeDivisor F'),
      e.hom Q.genericPoint = Q'.genericPoint → ∀ u : (RationalFunctions F')ˣ,
        Q.ord (ε u) = Q'.ord u := by
    intro Q Q' hQ u
    haveI : IsIso (e.hom.stalkMap Q.genericPoint) := inferInstance
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q']
    have := MMP.Positivity.ord_functionFieldMap_of_isIso e.hom Q Q' hQ
      (rationalFunctionsEquivFunctionField F' u)
    simpa [ε] using this
  refine ⟨fun i => ε (ψ' i), ?_⟩
  ext Q
  have hc : Order.coheight (e.hom Q.genericPoint) = 1 := by
    rw [hcoh, Q.coheight_genericPoint]
  let Q' : PrimeDivisor F' := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc
  have hQ' : e.hom Q.genericPoint = Q'.genericPoint :=
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).symm
  have hjj : j Q.genericPoint = j' Q'.genericPoint := by
    rw [← hj, ← hQ']; rfl
  have h1 := congrArg (fun E : RDivisor F' => E.coeff Q') h
  simp only [DivisorWithCoeffs.coeff_sub] at h1 ⊢
  rw [coeff_restrictAlong_congr j j' D hjj, coeff_restrictAlong_congr j j' D' hjj, h1]
  simp only [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change ((principalDivisor (ψ' i)).coeff Q' : ℝ) = ((principalDivisor (ε (ψ' i))).coeff Q : ℝ)
  rw [coeff_principalDivisor, coeff_principalDivisor, hord Q Q' hQ']

/-- Every morphism from a reduced scheme to `U` factors through the reduced subscheme of `U`. -/
private theorem nil_le_ker {X U : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (π : X ⟶ U) :
    U.nilradical ≤ π.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro V x hx
  have hx' : x ∈ ((⊥ : U.IdealSheafData).ideal V).radical := by
    rw [← Scheme.IdealSheafData.radical_ideal]; exact hx
  have hb : (⊥ : U.IdealSheafData).ideal V = ⊥ := rfl
  rw [hb] at hx'
  obtain ⟨n, hn⟩ := hx'
  haveI : _root_.IsReduced Γ(X, π ⁻¹ᵁ (V : U.Opens)) :=
    AlgebraicGeometry.IsReduced.component_reduced _
  have : IsNilpotent (π.app V x) := ⟨n, by rw [← map_pow, Ideal.mem_bot.mp hn, map_zero]⟩
  exact (RingHom.mem_ker.mpr (IsReduced.eq_zero _ this))

private theorem exists_closedImmersion_reduced (U : Scheme.{u}) :
    ∃ (V : Scheme.{u}) (ι : V ⟶ U), Mono ι ∧ AlgebraicGeometry.IsReduced V ∧
      Function.Surjective ι ∧ Topology.IsEmbedding ι ∧
      ∀ (T : Scheme.{u}) [AlgebraicGeometry.IsReduced T] (f : T ⟶ U),
        ∃ f' : T ⟶ V, f' ≫ ι = f := by
  refine ⟨U.nilradical.subscheme, U.nilradical.subschemeι, inferInstance,
    isReduced_nilradical_subscheme U, ?_, ?_, ?_⟩
  · intro u
    have : u ∈ Set.range U.nilradical.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      have : (U.nilradical.support : Set U) = Set.univ := by
        rw [Scheme.nilradical, Scheme.IdealSheafData.support_radical,
          Scheme.IdealSheafData.support_bot]; rfl
      rw [this]; trivial
    exact this
  · exact U.nilradical.subschemeι.isEmbedding
  · intro T _ f
    exact ⟨IsClosedImmersion.lift _ f (by
      rw [Scheme.IdealSheafData.ker_subschemeι]; exact nil_le_ker f),
      IsClosedImmersion.lift_fac _ _ _⟩

private theorem exists_specMap_residueField {U V : Scheme.{u}} (ι : V ⟶ U) (x : V) (y : U)
    (h : ι x = y) :
    ∃ φ : U.residueField y ⟶ V.residueField x,
      Spec.map φ ≫ U.fromSpecResidueField y = V.fromSpecResidueField x ≫ ι := by
  subst h
  exact ⟨_, ι.SpecMap_residueFieldMap_fromSpecResidueField x⟩

open CategoryTheory.Limits in
/-- Fibres are unchanged by a factorization through a monomorphism `ι : V ⟶ U` through which
every morphism from a reduced scheme factors. -/
private theorem exists_fiberIso {X U V : Scheme.{u}} (ι : V ⟶ U) [Mono ι]
    (hlift : ∀ (T : Scheme.{u}) [AlgebraicGeometry.IsReduced T] (f : T ⟶ U),
      ∃ f' : T ⟶ V, f' ≫ ι = f)
    (π : X ⟶ U) (π' : X ⟶ V) (hπ : π' ≫ ι = π) (y : U) :
    ∃ (x : V) (_ : ι x = y) (e : π.fiber y ≅ π'.fiber x), e.hom ≫ π'.fiberι x = π.fiberι y := by
  obtain ⟨st, hst⟩ := hlift (Spec (U.residueField y)) (U.fromSpecResidueField y)
  obtain ⟨x, θ, hdec⟩ : ∃ (x : V) (θ : V.residueField x ⟶ U.residueField y),
      st = Spec.map θ ≫ V.fromSpecResidueField x := by
    have := (Scheme.SpecToEquivOfField (U.residueField y) V).symm_apply_apply st
    rw [Scheme.SpecToEquivOfField_symm_apply] at this
    exact ⟨_, _, this.symm⟩
  have hix : ι x = y := by
    let p : Spec (U.residueField y) := IsLocalRing.closedPoint _
    have h1 : (U.fromSpecResidueField y) p = y := Scheme.fromSpecResidueField_apply y p
    have h2 : st p = x := by
      rw [hdec]
      change V.fromSpecResidueField x (Spec.map θ p) = x
      exact Scheme.fromSpecResidueField_apply x _
    rw [← h1, ← hst]
    change ι x = ι (st p)
    rw [h2]
  obtain ⟨φ, hφ⟩ := exists_specMap_residueField ι x y hix
  haveI : Mono (U.fromSpecResidueField y) := inferInstance
  haveI : Mono (V.fromSpecResidueField x) := inferInstance
  haveI : Mono (π.fiberι y) := pullback.fst_of_mono
  have c1 : π.fiberι y ≫ π' = (π.fiberToSpecResidueField y ≫ Spec.map θ) ≫
      V.fromSpecResidueField x := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, Category.assoc, hπ,
      Scheme.Hom.fiber_fac, ← hst, hdec, Category.assoc]
  have c2 : π'.fiberι x ≫ π = (π'.fiberToSpecResidueField x ≫ Spec.map φ) ≫
      U.fromSpecResidueField y := by
    rw [Category.assoc, hφ, ← Category.assoc, ← hπ, ← Category.assoc, Scheme.Hom.fiber_fac]
  let a' : π.fiber y ⟶ π'.fiber x :=
    pullback.lift (π.fiberι y) (π.fiberToSpecResidueField y ≫ Spec.map θ) c1
  let a : π'.fiber x ⟶ π.fiber y :=
    pullback.lift (π'.fiberι x) (π'.fiberToSpecResidueField x ≫ Spec.map φ) c2
  have ha' : a' ≫ π'.fiberι x = π.fiberι y := pullback.lift_fst _ _ _
  have ha : a ≫ π.fiberι y = π'.fiberι x := pullback.lift_fst _ _ _
  haveI : Mono (π'.fiberι x) := pullback.fst_of_mono
  refine ⟨x, hix, ⟨a', a, ?_, ?_⟩, ha'⟩
  · rw [← cancel_mono (π.fiberι y), Category.assoc, ha, ha', Category.id_comp]
  · rw [← cancel_mono (π'.fiberι x), Category.assoc, ha', ha, Category.id_comp]

private theorem isIso_stalkMap_of_isIso' {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    IsIso (f.stalkMap x) :=
  (AlgebraicGeometry.IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 x

private theorem isReduced_of_isNormal' (A : Scheme.{u}) [IsNormal A] :
    AlgebraicGeometry.IsReduced A := inferInstance

private theorem isIso_stalkMap_of_iso {A B : Scheme.{u}} (e : A ≅ B) (p : B) :
    IsIso (e.inv.stalkMap p) :=
  haveI : IsIso e.inv := inferInstance
  isIso_stalkMap_of_isIso' e.inv p

/-- Normality is invariant under isomorphism of schemes. -/
private theorem isNormal_of_iso {A B : Scheme.{u}} (e : A ≅ B) [IsNormal A] : IsNormal B := by
  refine
    { stalk_isDomain := fun p => ?_
      stalk_normal := fun p => ?_ }
  · have := IsNormal.stalk_isDomain (X := A) (e.inv p)
    haveI := isIso_stalkMap_of_iso e p
    exact Function.Injective.isDomain _
      (asIso (e.inv.stalkMap p)).commRingCatIsoToRingEquiv.symm.injective
  · have := IsNormal.stalk_normal (X := A) (e.inv p)
    haveI := isIso_stalkMap_of_iso e p
    exact IsIntegrallyClosed.of_equiv (asIso (e.inv.stalkMap p)).commRingCatIsoToRingEquiv

/-- The homeomorphism of underlying spaces induced by an isomorphism of schemes. -/
private def homeoOfIso' {A B : Scheme.{u}} (e : A ≅ B) : A ≃ₜ B :=
  TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)

/-- If `D ∼_{ℝ,U} D'` along `π : X ⟶ U`, then the restrictions of `D` and `D'` to the generic
fibre `j : X_η ⟶ X` are `ℝ`-linearly equivalent: `j^♮ D - j^♮ D' = ∑ᵢ tᵢ div_{X_η}(ψᵢ)` for
finitely many real numbers `tᵢ` and units `ψᵢ` of the rational functions of `X_η`. -/
@[mmp "lem_bpr_generic_fibre_linear_equivalence"]
public theorem RLinearlyEquivalentOver.exists_restrictAlong_fiberι_sub_eq_sum
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IrreducibleSpace U] {π : X ⟶ U}
    [IsNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {D D' : RDivisor X} (h : RLinearlyEquivalentOver π D D') :
    ∃ (k : ℕ) (t : Fin k → ℝ) (ψ : Fin k → (RationalFunctions (π.fiber (genericPoint U)))ˣ),
      D.restrictAlong (π.fiberι (genericPoint U)) -
          D'.restrictAlong (π.fiberι (genericPoint U)) =
        ∑ i, t i • Divisor.toRDivisor (principalDivisor (ψ i)) := by
  classical
  haveI : AlgebraicGeometry.IsReduced X := isReduced_of_isNormal' X
  haveI : AlgebraicGeometry.IsReduced (π.fiber (genericPoint U)) :=
    isReduced_of_isNormal' (π.fiber (genericPoint U))
  obtain ⟨V, ι, hmono, hVred, hsurj, hemb, hlift⟩ := exists_closedImmersion_reduced U
  haveI := hmono
  haveI := hVred
  obtain ⟨π', hπ⟩ := hlift X π
  let hh : V ≃ₜ U := hemb.toHomeomorphOfSurjective hsurj
  haveI : IrreducibleSpace V := by
    rw [irreducibleSpace_def]
    have := (IrreducibleSpace.isIrreducible_univ U).image hh.symm
      hh.symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective hh.symm.surjective] at this
  haveI : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced V
  have hη : ι (genericPoint V) = genericPoint U := by
    have h1 := (genericPoint_spec V).image ι.continuous
    rw [Set.image_univ_of_surjective hsurj, closure_univ] at h1
    exact h1.eq (genericPoint_spec U)
  obtain ⟨x, hx, e, he⟩ := exists_fiberIso ι hlift π π' hπ (genericPoint U)
  have hxη : x = genericPoint V := hemb.injective (hx.trans hη.symm)
  subst hxη
  haveI : IsDominant e.hom := inferInstance
  haveI : IrreducibleSpace (π'.fiber (genericPoint V)) := irreducibleSpace_of_isDominant'' e.hom
  haveI : IsLocallyNoetherian (π'.fiber (genericPoint V)) :=
    isLocallyNoetherian_of_isOpenImmersion e.inv
  haveI : CompactSpace (π'.fiber (genericPoint V)) :=
    (homeoOfIso' e).compactSpace
  haveI : IsNoetherian (π'.fiber (genericPoint V)) := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsNormal (π'.fiber (genericPoint V)) := isNormal_of_iso e
  have hj' : π'.fiberι (genericPoint V) = e.inv ≫ π.fiberι (genericPoint U) := by
    rw [← he]; simp
  haveI : IsDominant (π'.fiberι (genericPoint V)) := by rw [hj']; infer_instance
  have h' : RLinearlyEquivalentOver π' D D' := by
    obtain ⟨k, l, r, φ, s, L, hL, hD⟩ := h
    refine ⟨k, l, r, φ, s, L, fun j => ?_, hD⟩
    obtain ⟨hc, 𝒩, h𝒩, ⟨eL⟩⟩ := hL j
    exact ⟨hc, (Scheme.Modules.pullback ι).obj 𝒩,
      Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj ι 𝒩,
      ⟨eL ≪≫ ((Scheme.Modules.pullbackCongr hπ).symm.app 𝒩) ≪≫
        ((Scheme.Modules.pullbackComp π' ι).app 𝒩).symm⟩⟩
  obtain ⟨k, t, ψ', h''⟩ := exists_restrictAlong_fiberι_sub_eq_sum_of_isIntegral h'
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : AlgebraicGeometry.IsReduced (π'.fiber (genericPoint V)) :=
    isReduced_of_isOpenImmersion e.inv
  haveI : IsIntegral (π'.fiber (genericPoint V)) := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨ψ, hψ⟩ := exists_sub_eq_sum_of_iso e (π.fiberι (genericPoint U))
    (π'.fiberι (genericPoint V)) he h''
  exact ⟨k, t, ψ, hψ⟩

end MMP.Mori.RDivisor

end
