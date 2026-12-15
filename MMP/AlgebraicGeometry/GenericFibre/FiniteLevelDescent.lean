module
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Geometrically.IntegralProperNormal
public import MMP.AlgebraicGeometry.Geometrically.NormalPerfectField

/-!
# A real linear relation on the geometric generic fibre is defined over a finite extension

Let `π : X ⟶ U` be a dominant proper morphism from a normal integral scheme to an integral scheme,
with generic point `η`, generic fibre `X_η` and Stein field `K' = Γ(X_η, 𝒪_{X_η})`. Let `Ω` be an
algebraically closed field of characteristic zero and `ι : K' → Ω` a ring homomorphism with `Ω`
algebraic over `ι(K')`, let `Y = X_η ×_{Spec K', ι} Spec Ω` be the geometric generic fibre and
`q : Y ⟶ X_η` its projection. Suppose that `D'` is an `ℝ`-divisor on `X_η` and `G' ≥ 0` an
`ℝ`-divisor on `Y` with `q^♮ D' - G' = ∑ᵢ rᵢ div(φᵢ)` for real numbers `rᵢ` and rational
functions `φᵢ` of `Y`. Then the relation is already defined over a finite extension: there are a
subfield `ι(K') ⊆ L ⊆ Ω` of finite degree over `ι(K')`, an effective `ℝ`-divisor `G_L` on
`X_L = X_η ×_{Spec K', ι} Spec L` and rational functions `ψᵢ` of `X_L` with
`p^♮ D' - G_L = ∑ᵢ rᵢ div(ψᵢ)`, where `p : X_L ⟶ X_η` is the projection. The scheme `X_L` is
normal and integral, so these divisors are defined.

The rational functions `φᵢ` involve only finitely many elements of `Ω`, all algebraic over
`ι(K')`; over the subextension they generate, the `φᵢ` descend to functions `ψᵢ` of `X_L`. Put
`G_L = p^♮ D' - ∑ᵢ rᵢ div(ψᵢ)`. Comparing coefficients along the surjection of prime divisors of
`Y` onto those of `X_L` (the order of vanishing is unchanged by the unramified extension `Ω / L`)
shows that `G_L` is effective, because each coefficient of `G_L` is a coefficient of `G'`.

## Main results

* `Scheme.Hom.exists_subfield_finite_restrictAlong_sub_eq_sum`: the descent of the relation to a
  finite subextension.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal complex projective varieties and
`Ω = ℂ`. Here `π` is dominant and proper (a projective morphism is proper), `X` is normal and
integral and `U` integral, and `ℂ` is replaced by any algebraically closed field `Ω` of
characteristic zero algebraic over `ι(K')`, which is then a separable closure of `ι(K')`.

The subfield `L` is a `Subfield Ω` containing the image of `ι`; `X_L` is the geometric generic
fibre `π.geometricGenericFibre` along the corestriction `ι.codRestrict L`, and "finite degree over
`ι(K')`" is finiteness of that ring homomorphism. The projections `q` and `p` are `pullback.fst`.

The restriction `q^♮` and the principal divisors on `Y` require `Y` to be Noetherian, integral and
normal and `q` to be dominant; these hold in this setting and are taken as instance hypotheses.
For `X_L`, the corresponding facts are part of the conclusion.

The proof does not descend the components of `G'`: the divisor `G_L` is defined from the
descended functions, and its effectivity is read off from `G'` after lifting each prime divisor of
`X_L` to `Y` along the base change `Y ⟶ X_L` of `Spec Ω ⟶ Spec L`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

open MMP.Mori

section Tower

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
 {E E' : Type u} [Field E] [Field E']

private noncomputable abbrev YE (ι : k →+* E) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom ι))

private noncomputable def tower (ιE : k →+* E) (ιE' : k →+* E') (j : E →+* E')
    (hj : j.comp ιE = ιE') : YE f ιE' ⟶ YE f ιE :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom j)) (by
    rw [Category.assoc, ← Spec.map_comp, pullback.condition]
    subst hj
    rfl)

private theorem tower_fst (ιE : k →+* E) (ιE' : k →+* E') (j : E →+* E')
    (hj : j.comp ιE = ιE') : tower f ιE ιE' j hj ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [tower]

private theorem tower_snd (ιE : k →+* E) (ιE' : k →+* E') (j : E →+* E')
    (hj : j.comp ιE = ιE') : tower f ιE ιE' j hj ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom j) := by
  simp [tower]

private theorem tower_isPullback (ιE : k →+* E) (ιE' : k →+* E') (j : E →+* E')
    (hj : j.comp ιE = ιE') : IsPullback (tower f ιE ιE' j hj) (pullback.snd _ _)
      (pullback.snd _ _) (Spec.map (CommRingCat.ofHom j)) := by
  subst hj
  refine IsPullback.of_right ?_ (tower_snd f ιE _ j rfl)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ιE))).flip.flip
  rw [tower_fst, ← Spec.map_comp]
  exact IsPullback.of_hasPullback f _

end Tower

section Orders

/-- The closed fibre of a stalk map is reduced for the composite with an isomorphism. -/
private theorem isReduced_stalk_quotient_of_iso {Y Y' W : Scheme.{u}} (e : Y ≅ Y') (θ' : Y' ⟶ W)
    (θ : Y ⟶ W) (hθ : e.hom ≫ θ' = θ)
    (h : ∀ y' : Y', _root_.IsReduced (Y'.presheaf.stalk y' ⧸
      (IsLocalRing.maximalIdeal (W.presheaf.stalk (θ' y'))).map (θ'.stalkMap y').hom))
    (y : Y) : _root_.IsReduced (Y.presheaf.stalk y ⧸
      (IsLocalRing.maximalIdeal (W.presheaf.stalk (θ y))).map (θ.stalkMap y).hom) := by
  subst hθ
  haveI : IsOpenImmersion e.hom := @IsOpenImmersion.of_isIso _ _ e.hom (Iso.isIso_hom e)
  have hiso : IsIso (e.hom.stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom y
  refine IsLocalRing.isReduced_quotient_map_of_ringEquiv (RingEquiv.refl _)
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.symm _ _ ?_ (h (e.hom y))
  intro a
  rw [Scheme.Hom.stalkMap_comp, RingEquiv.symm_apply_eq]
  rfl

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
 {E E' : Type u} [Field E] [Field E']

/-- The closed fibres of the stalk maps of the tower projection are reduced. -/
private theorem tower_isReduced [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE')
    (y : YE f ιE') : _root_.IsReduced ((YE f ιE').presheaf.stalk y ⧸
      (IsLocalRing.maximalIdeal ((YE f ιE).presheaf.stalk (tower f ιE ιE' _ hj y))).map
        ((tower f ιE ιE' _ hj).stalkMap y).hom) :=
  isReduced_stalk_quotient_of_iso (tower_isPullback f ιE ιE' _ hj).isoPullback
    (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom ιE)))
      (Spec.map (CommRingCat.ofHom (algebraMap E E')))) (tower f ιE ιE' _ hj)
    (IsPullback.isoPullback_hom_fst _)
    (fun y' => isReduced_quotient_stalkMap_pullback_fst
      (pullback.snd f (Spec.map (CommRingCat.ofHom ιE))) y') y

/-- **Orders of vanishing along the tower projection.** `ord_Q(θ^* ψ) = ord_P(ψ)` when `P` has
generic point `θ(ξ_Q)`. -/
private theorem tower_ord [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE')
    [IsIntegral (YE f ιE)] [IsLocallyNoetherian (YE f ιE)] [IsNormal (YE f ιE)]
    [IsIntegral (YE f ιE')] [IsLocallyNoetherian (YE f ιE')] [IsNormal (YE f ιE')]
    [IsDominant (tower f ιE ιE' _ hj)]
    (Q : Mori.PrimeDivisor (YE f ιE')) (P : Mori.PrimeDivisor (YE f ιE))
    (hP : P.genericPoint = tower f ιE ιE' _ hj Q.genericPoint)
    (φ : (RationalFunctions (YE f ιE))ˣ) :
    Q.ord (Units.map
      ((rationalFunctionsEquivFunctionField (YE f ιE')).symm.toRingHom.comp
        ((functionFieldMap (tower f ιE ιE' _ hj)).comp
          (rationalFunctionsEquivFunctionField (YE f ιE)).toRingHom)).toMonoidHom φ) = P.ord φ := by
  have key := (tower f ιE ιE' _ hj).ord_functionFieldMap_of_isReduced Q P hP
    (tower_isReduced f ιE ιE' hj Q.genericPoint) (rationalFunctionsEquivFunctionField (YE f ιE) φ)
  rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P]
  simpa using key

end Orders

section Surj

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
 {E E' : Type u} [Field E] [Field E']

private theorem specMap_integralHom [Algebra E E'] [Algebra.IsAlgebraic E E'] :
    IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap E E'))) := by
  rw [IsIntegralHom.SpecMap_iff]
  have : Algebra.IsIntegral E E' := inferInstance
  exact this.isIntegral

private theorem specMap_flat [Algebra E E'] :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap E E'))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  show RingHom.Flat (algebraMap E E')
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

private theorem tower_integralHom [Algebra E E'] [Algebra.IsAlgebraic E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE') :
    IsIntegralHom (tower f ιE ιE' _ hj) := by
  haveI := specMap_integralHom (E := E) (E' := E')
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsIntegralHom) (tower_isPullback f ιE ιE' _ hj).flip ‹_›

private theorem tower_flat [Algebra E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE') :
    Flat (tower f ιE ιE' _ hj) := by
  haveI := specMap_flat (E := E) (E' := E')
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Flat) (tower_isPullback f ιE ιE' _ hj).flip ‹_›

private theorem tower_surjective [Algebra E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE') :
    Surjective (tower f ιE ιE' _ hj) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap E E'))) := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Surjective) (tower_isPullback f ιE ιE' _ hj).flip ‹_›

/-- An open affine neighbourhood of any point of a scheme. -/
private theorem exists_isAffineOpen_mem' {W : Scheme.{u}} (z : W) :
    ∃ V : W.Opens, IsAffineOpen V ∧ z ∈ V := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens)
    (show z ∈ (⊤ : W.Opens) from trivial)
  exact ⟨V, hV, hz⟩

/-- **Incomparability** for an integral morphism. -/
private theorem eq_of_specializes_of_isIntegralHom' {X W : Scheme.{u}} (θ : X ⟶ W)
    [IsIntegralHom θ] (a b : X) (hab : a ⤳ b) (h : θ a = θ b) : a = b := by
  obtain ⟨V, hV, hz⟩ := exists_isAffineOpen_mem' (θ b)
  have hU : IsAffineOpen (θ ⁻¹ᵁ V) := IsAffineHom.isAffine_preimage V hV
  have hbU : b ∈ θ ⁻¹ᵁ V := hz
  have haU : a ∈ θ ⁻¹ᵁ V := hab.mem_open (θ ⁻¹ᵁ V).isOpen hbU
  obtain ⟨qa, rfl⟩ : a ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact haU
  obtain ⟨qb, rfl⟩ : b ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hbU
  have hsq : Spec.map (θ.app V) ≫ hV.fromSpec = hU.fromSpec ≫ θ := by
    have := IsAffineOpen.SpecMap_appLE_fromSpec θ hV hU le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at this
  have hint := IsIntegralHom.isIntegral_app θ V hV
  have key : ∀ q, θ (hU.fromSpec q) = hV.fromSpec (Spec.map (θ.app V) q) := by
    intro q
    calc θ (hU.fromSpec q) = (hU.fromSpec ≫ θ) q := rfl
      _ = (Spec.map (θ.app V) ≫ hV.fromSpec) q := by rw [hsq]
      _ = _ := rfl
  rw [key, key] at h
  have hinj := (Scheme.Hom.isOpenEmbedding hV.fromSpec).injective h
  have hspec : qa ⤳ qb :=
    (Scheme.Hom.isOpenEmbedding hU.fromSpec).isInducing.specializes_iff.mp hab
  by_contra hne
  have hne' : qa ≠ qb := fun e => hne (by rw [e])
  letI : Algebra Γ(W, V) Γ(X, θ ⁻¹ᵁ V) := (θ.app V).hom.toAlgebra
  haveI : Algebra.IsIntegral Γ(W, V) Γ(X, θ ⁻¹ᵁ V) := ⟨hint⟩
  haveI := qa.isPrime
  have hlt : qa.asIdeal < qb.asIdeal :=
    lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
      (fun e => hne' (PrimeSpectrum.ext e))
  exact (Ideal.IsIntegral.under_lt_under (R := Γ(W, V)) hlt).ne
    (congrArg PrimeSpectrum.asIdeal hinj)

/-- A generalizing map with incomparability preserves the coheight of points. -/
private theorem coheight_eq_of_generalizingMap' {X W : Scheme.{u}} (θ : X ⟶ W)
    (hG : GeneralizingMap θ) (hI : ∀ a b : X, a ⤳ b → θ a = θ b → a = b) (y : X) :
    Order.coheight y = Order.coheight (θ y) := by
  have hlt : StrictMono θ := by
    intro a b hab
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at hab ⊢
    refine ⟨hab.1.map θ.continuous, fun h => hab.2 ?_⟩
    have : θ b = θ a := (h.antisymm (hab.1.map θ.continuous)).eq.symm
    rw [hI b a hab.1 this]
  refine Order.coheight_eq_of_strictMono θ hlt ?_ y
  intro a z haz
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at haz
  obtain ⟨a', ha', rfl⟩ := hG haz.1
  refine ⟨a', ?_, rfl⟩
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
  exact ⟨ha', fun h => haz.2 (h.map θ.continuous)⟩

/-- Every prime divisor of `Y_E` is the image of the generic point of a prime divisor of
`Y_{E'}`. -/
private theorem exists_prime_tower [Algebra E E'] [Algebra.IsAlgebraic E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE')
    (T : Mori.PrimeDivisor (YE f ιE)) :
    ∃ Q : Mori.PrimeDivisor (YE f ιE'), tower f ιE ιE' _ hj Q.genericPoint = T.genericPoint := by
  haveI := tower_integralHom f ιE ιE' hj
  haveI := tower_flat f ιE ιE' hj
  haveI := tower_surjective f ιE ιE' hj
  obtain ⟨y, hy⟩ := Surjective.surj (f := tower f ιE ιE' _ hj) T.genericPoint
  have hco : Order.coheight y = 1 := by
    rw [coheight_eq_of_generalizingMap' (tower f ιE ιE' _ hj)
      (Flat.generalizingMap _) (eq_of_specializes_of_isIntegralHom' _) y, hy]
    exact AlgebraicGeometry.PrimeDivisor.coheight_genericPoint T
  have hg : Mori.PrimeDivisor.genericPoint
      (AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hco) = y :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y hco
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hco, by rw [hg, hy]⟩

end Surj

section Reduction

/-- The pull-back of nonzero rational functions along a dominant morphism of integral schemes. -/
private noncomputable abbrev pullRF {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W]
    (θ : Y ⟶ W) [IsDominant θ] : (RationalFunctions W)ˣ →* (RationalFunctions Y)ˣ :=
  Units.map ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
    ((functionFieldMap θ).comp (rationalFunctionsEquivFunctionField W).toRingHom)).toMonoidHom

open scoped Classical in
private theorem coeff_restrictAlong_eq {R : Type*} [Zero R] {X Y' : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X] (f : X ⟶ Y') [IsDominant f]
    (D : DivisorWithCoeffs R Y') (Q : Mori.PrimeDivisor X) :
    (DivisorWithCoeffs.restrictAlong f D).coeff Q =
      if hQ : Order.coheight (f Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := rfl

private theorem coeff_restrictAlong_comp {R : Type*} [Zero R] {Y W S : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W]
    (θ : Y ⟶ W) [IsDominant θ] (p : W ⟶ S) [IsDominant p] [IsDominant (θ ≫ p)]
    (D : DivisorWithCoeffs R S) (Q : Mori.PrimeDivisor Y) (T : Mori.PrimeDivisor W)
    (hT : T.genericPoint = θ Q.genericPoint) :
    (DivisorWithCoeffs.restrictAlong (θ ≫ p) D).coeff Q =
      (DivisorWithCoeffs.restrictAlong p D).coeff T := by
  rw [coeff_restrictAlong_eq, coeff_restrictAlong_eq]
  have : (θ ≫ p) Q.genericPoint = p T.genericPoint := by rw [hT]; rfl
  generalize hx : (θ ≫ p) Q.genericPoint = x at *
  generalize hy : p T.genericPoint = y at *
  subst this
  rfl

/-- The coefficient of a real combination of principal divisors. -/
private theorem coeff_sum_principal {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] {m : ℕ} (r : Fin m → ℝ) (ψ : Fin m → (RationalFunctions W)ˣ)
    (T : Mori.PrimeDivisor W) :
    (∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i))).coeff T =
      ∑ i, r i * (T.ord (ψ i) : ℝ) := by
  show (∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i))) T = _
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply]
  rfl

/-- **Descent of a real linear relation along a dominant morphism.** -/
private theorem exists_effective_of_descent {Y W S : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [TopologicalSpace.NoetherianSpace Y]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [TopologicalSpace.NoetherianSpace W]
    (θ : Y ⟶ W) [IsDominant θ] (p : W ⟶ S) [IsDominant p] (q : Y ⟶ S) [IsDominant q]
    (hq : θ ≫ p = q)
    (hsurj : ∀ T : Mori.PrimeDivisor W, ∃ Q : Mori.PrimeDivisor Y,
      θ Q.genericPoint = T.genericPoint)
    (hord : ∀ (Q : Mori.PrimeDivisor Y) (T : Mori.PrimeDivisor W),
      T.genericPoint = θ Q.genericPoint → ∀ ψ : (RationalFunctions W)ˣ,
        Q.ord (pullRF θ ψ) = T.ord ψ)
    (D' : RDivisor S) (G' : RDivisor Y) (hG' : 0 ≤ G') {m : ℕ} (r : Fin m → ℝ)
    (φ : Fin m → (RationalFunctions Y)ˣ) (ψ : Fin m → (RationalFunctions W)ˣ)
    (hψ : ∀ i, pullRF θ (ψ i) = φ i)
    (h : DivisorWithCoeffs.restrictAlong q D' - G' =
      ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (φ i))) :
    ∃ G_L : RDivisor W, 0 ≤ G_L ∧ DivisorWithCoeffs.restrictAlong p D' - G_L =
      ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i)) := by
  subst hq
  refine ⟨DivisorWithCoeffs.restrictAlong p D' -
    ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i)), ?_, sub_sub_cancel _ _⟩
  intro T
  obtain ⟨Q, hQ⟩ := hsurj T
  have hc : (DivisorWithCoeffs.restrictAlong (θ ≫ p) D' - G').coeff Q =
      (∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (φ i))).coeff Q := by rw [h]
  have h1 : (DivisorWithCoeffs.restrictAlong (θ ≫ p) D').coeff Q =
      (DivisorWithCoeffs.restrictAlong p D').coeff T :=
    coeff_restrictAlong_comp θ p D' Q T hQ.symm
  have h2 : ∀ i, (Q.ord (φ i) : ℝ) = (T.ord (ψ i) : ℝ) := fun i => by
    rw [← hψ i, hord Q T hQ.symm]
  rw [coeff_sum_principal] at hc
  have hS : (∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i))) T =
      ∑ i, r i * (T.ord (ψ i) : ℝ) := coeff_sum_principal r ψ T
  have hc' : (DivisorWithCoeffs.restrictAlong (θ ≫ p) D') Q - G' Q =
      ∑ i, r i * (T.ord (ψ i) : ℝ) := by
    have := hc
    simp only [h2] at this
    exact this
  have h1' : (DivisorWithCoeffs.restrictAlong (θ ≫ p) D') Q =
      (DivisorWithCoeffs.restrictAlong p D') T := h1
  have hG : (0 : ℝ) ≤ G' Q := hG' Q
  rw [Finsupp.sub_apply, hS]
  show (0 : ℝ) ≤ _
  linarith

end Reduction

section Tensor

open scoped TensorProduct

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- The map `A ⊗ L → A ⊗ Ω` for an intermediate field `L`. -/
private noncomputable abbrev tensorIncl (L : IntermediateField k Ω) :
    A ⊗[k] L →ₐ[k] A ⊗[k] Ω :=
  Algebra.TensorProduct.map (AlgHom.id k A) L.val

private theorem range_tensorIncl_mono {L L' : IntermediateField k Ω} (h : L ≤ L') :
    (tensorIncl (A := A) L).range ≤ (tensorIncl (A := A) L').range := by
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a c => exact ⟨a ⊗ₜ ⟨c.1, h c.2⟩, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, hx', hy', map_add]⟩

private theorem exists_finite_tensor [Algebra.IsAlgebraic k Ω] (x : A ⊗[k] Ω) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      x ∈ (tensorIncl (A := A) L).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, 0, by simp⟩
  | tmul a c =>
    have hc : IsIntegral k c := Algebra.IsAlgebraic.isIntegral.isIntegral c
    refine ⟨IntermediateField.adjoin k {c}, IntermediateField.adjoin.finiteDimensional hc,
      a ⊗ₜ ⟨c, IntermediateField.subset_adjoin k {c} rfl⟩, by simp⟩
  | add x y hx hy =>
    obtain ⟨L₁, h₁, hx⟩ := hx
    obtain ⟨L₂, h₂, hy⟩ := hy
    refine ⟨L₁ ⊔ L₂, inferInstance, ?_⟩
    exact add_mem (range_tensorIncl_mono le_sup_left hx) (range_tensorIncl_mono le_sup_right hy)

private theorem exists_finite_tensor_family [Algebra.IsAlgebraic k Ω] {ι : Type*} [Finite ι]
    (x : ι → A ⊗[k] Ω) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∀ i, x i ∈ (tensorIncl (A := A) L).range := by
  choose L hL hx using fun i => exists_finite_tensor (k := k) (A := A) (x i)
  haveI : ∀ i, FiniteDimensional k (L i) := hL
  haveI := Fintype.ofFinite ι
  refine ⟨⨆ i, L i, IntermediateField.finiteDimensional_iSup_of_finite, fun i => ?_⟩
  exact range_tensorIncl_mono (le_iSup L i) (hx i)

end Tensor

section Chart

open scoped TensorProduct

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- The `k`-algebra structure on sections over an open. -/
@[instance_reducible] private noncomputable def algU (U : Z.Opens) : Algebra k Γ(Z, U) :=
  (CommRingCat.ofHom (Scheme.ΓSpecIso (.of k)).inv.hom ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra

private theorem exists_chart (U : Z.Opens) (hU : IsAffineOpen U) (E : Type u) [Field E]
    [Algebra k E] (z : Z) (hz : z ∈ U) :
    letI := algU f U
    ∃ g : Spec (CommRingCat.of (Γ(Z, U) ⊗[k] E)) ⟶ YE f (algebraMap k E),
      IsOpenImmersion g ∧ Nonempty (Spec (CommRingCat.of (Γ(Z, U) ⊗[k] E))) ∧
      g ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] E)) ≫
          hU.fromSpec ∧
      g ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := Γ(Z, U)) (B := E)).toRingHom) := by
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k E))) := inferInstance
  haveI : Surjective (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) :=
    inferInstance
  obtain ⟨y, hy⟩ := Surjective.surj
    (f := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) z
  have hyU : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) y ∈ U := by
    rw [hy]; exact hz
  obtain ⟨hV, e, h1, h2, -, -⟩ := affineBaseChangeLocalModel k E Z f y U hU hyU
  haveI : IsOpenImmersion e.inv := @IsOpenImmersion.of_isIso _ _ e.inv (Iso.isIso_inv e)
  refine ⟨e.inv ≫ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⁻¹ᵁ U).ι,
    inferInstance, ⟨e.hom ⟨y, hyU⟩⟩, ?_, ?_⟩
  · have h3 : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⁻¹ᵁ U).ι ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) =
        Scheme.Hom.resLE (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) U
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⁻¹ᵁ U) le_rfl ≫ U.ι := by
      simp
    rw [Category.assoc, h3, (Iso.eq_inv_comp e).mpr h1, ← hU.isoSpec_inv_ι]
    simp
  · rw [Category.assoc, ← h2, Iso.inv_hom_id_assoc]

private theorem algebraMap_comp_tower {Ω : Type u} [Field Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) :
    (algebraMap L Ω).comp (algebraMap k L) = algebraMap k Ω :=
  (IsScalarTower.algebraMap_eq k L Ω).symm

/-- The charts of `Y_L` and `Y_Ω` are compatible with the tower projection. -/
private theorem chart_natural (U : Z.Opens) (hU : IsAffineOpen U) {Ω : Type u} [Field Ω]
    [Algebra k Ω] (L : IntermediateField k Ω) :
    letI := algU f U
    ∀ (gL : Spec (CommRingCat.of (Γ(Z, U) ⊗[k] L)) ⟶ YE f (algebraMap k L))
      (gΩ : Spec (CommRingCat.of (Γ(Z, U) ⊗[k] Ω)) ⟶ YE f (algebraMap k Ω)),
      gL ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] L)) ≫
          hU.fromSpec →
      gL ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := Γ(Z, U)) (B := L)).toRingHom) →
      gΩ ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] Ω)) ≫
          hU.fromSpec →
      gΩ ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := Γ(Z, U)) (B := Ω)).toRingHom) →
      gΩ ≫ tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω) (algebraMap_comp_tower L) =
        Spec.map (CommRingCat.ofHom (tensorIncl (A := Γ(Z, U)) L).toRingHom) ≫ gL := by
  intro gL gΩ hL1 hL2 hΩ1 hΩ2
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, tower_fst, hΩ1, Category.assoc, hL1, ← Category.assoc (Spec.map _),
      ← Spec.map_comp]
    congr 2
  · rw [Category.assoc, tower_snd, ← Category.assoc, hΩ2, Category.assoc, hL2,
      ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    simp

end Chart

section FunctionField

/-- A dominant morphism of integral schemes maps the germ at the generic point of a section over
`O` to the germ at the generic point of its pull-back. -/
private theorem germ_functionFieldMap' {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (O : Y.Opens) (hy : genericPoint Y ∈ O)
    (hx : genericPoint X ∈ f ⁻¹ᵁ O) (s : Γ(Y, O)) :
    functionFieldMap f (Y.presheaf.germ O _ hy s) =
      X.presheaf.germ (f ⁻¹ᵁ O) _ hx (f.app O s) := by
  have hfx : f (genericPoint X) ∈ O := hx
  have := congrArg (fun g => g.hom s) (Scheme.Hom.germ_stalkMap f O (genericPoint X) hfx)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  unfold functionFieldMap
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

private theorem ff_comp_apply {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W) [IsDominant f] [IsDominant g] [IsDominant (f ≫ g)]
    (a : W.functionField) :
    functionFieldMap (f ≫ g) a = functionFieldMap f (functionFieldMap g a) := by
  suffices h : CommRingCat.ofHom (functionFieldMap (f ≫ g)) =
      CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap g)) from
    congrArg (fun φ : W.functionField ⟶ X.functionField ↦ φ.hom a) h
  apply Spec.map_injective
  apply (cancel_mono (W.fromSpecStalk (genericPoint W))).mp
  rw [functionFieldMap_fromSpecStalk (f ≫ g)]
  have hof : CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap g)) =
      CommRingCat.ofHom (functionFieldMap g) ≫ CommRingCat.ofHom (functionFieldMap f) := rfl
  rw [hof, Spec.map_comp, Category.assoc, functionFieldMap_fromSpecStalk g,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (functionFieldMap f))),
    functionFieldMap_fromSpecStalk f]
  exact (Category.assoc _ _ _).symm

private theorem ff_congr_apply {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) (a : Y.functionField) :
    functionFieldMap f a = functionFieldMap g a := by
  subst h; rfl

/-- Abstract descent of a rational function through compatible open charts. -/
private theorem ff_descent {SΩ SL YΩ YL : Scheme.{u}} [IsIntegral SΩ] [IsIntegral SL]
    [IsIntegral YΩ] [IsIntegral YL] (gΩ : SΩ ⟶ YΩ) (gL : SL ⟶ YL) (h : SΩ ⟶ SL) (θ : YΩ ⟶ YL)
    [IsDominant gΩ] [IsDominant gL] [IsDominant h] [IsDominant θ]
    [IsDominant (gΩ ≫ θ)] [IsDominant (h ≫ gL)] (hg : gΩ ≫ θ = h ≫ gL)
    (hbL : Function.Surjective (functionFieldMap gL))
    (hbΩ : Function.Injective (functionFieldMap gΩ)) (φ : YΩ.functionField)
    (η : SL.functionField) (hη : functionFieldMap h η = functionFieldMap gΩ φ) :
    ∃ ψ : YL.functionField, functionFieldMap θ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := hbL η
  refine ⟨ψ, hbΩ ?_⟩
  calc functionFieldMap gΩ (functionFieldMap θ ψ) = functionFieldMap (gΩ ≫ θ) ψ :=
        (ff_comp_apply gΩ θ ψ).symm
    _ = functionFieldMap (h ≫ gL) ψ := ff_congr_apply hg ψ
    _ = functionFieldMap h (functionFieldMap gL ψ) := ff_comp_apply h gL ψ
    _ = functionFieldMap gΩ φ := by rw [hψ, hη]

/-- The map from a ring `R` to the function field of `Spec R`. -/
private noncomputable def specToFF (R : CommRingCat.{u}) [IsIntegral (Spec R)] :
    R →+* (Spec R).functionField :=
  ((Spec R).germToFunctionField ⊤).hom.comp (Scheme.ΓSpecIso R).inv.hom

private theorem specToFF_fraction (R : CommRingCat.{u}) [IsIntegral (Spec R)]
    (ξ : (Spec R).functionField) :
    ∃ a b : R, b ≠ 0 ∧ ξ * specToFF R b = specToFF R a := by
  haveI : Nonempty (⊤ : (Spec R).Opens) := ⟨⟨Classical.arbitrary (Spec R), trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec R) ⊤ (isAffineOpen_top _)
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Spec R, ⊤)) ξ
  refine ⟨(Scheme.ΓSpecIso R).hom a, (Scheme.ΓSpecIso R).hom s, ?_, ?_⟩
  · intro h0
    have : s = 0 := by
      have := congrArg (Scheme.ΓSpecIso R).inv h0
      simpa using this
    exact nonZeroDivisors.ne_zero hs this
  · have hs0 : algebraMap Γ(Spec R, ⊤) (Spec R).functionField s ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective Γ(Spec R, ⊤) _)).mpr ?_
      exact nonZeroDivisors.ne_zero hs
    unfold specToFF
    simp only [RingHom.comp_apply]
    have e1 : ((Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom a)) = a := by simp
    have e2 : ((Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom s)) = s := by simp
    rw [e1, e2]
    exact div_mul_cancel₀ _ hs0

private theorem specToFF_map {R R' : CommRingCat.{u}} [IsIntegral (Spec R)] [IsIntegral (Spec R')]
    (m : R ⟶ R') [IsDominant (Spec.map m)] (x : R) :
    functionFieldMap (Spec.map m) (specToFF R x) = specToFF R' (m.hom x) := by
  have hnat : (Spec.map m).appTop ((Scheme.ΓSpecIso R).inv.hom x) =
      (Scheme.ΓSpecIso R').inv.hom (m.hom x) := by
    have := congrArg (fun g => g.hom ((Scheme.ΓSpecIso R).inv.hom x))
      (Scheme.ΓSpecIso_naturality m)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    have h2 : (Scheme.ΓSpecIso R').hom.hom ((Spec.map m).appTop
        ((Scheme.ΓSpecIso R).inv.hom x)) =
        (Scheme.ΓSpecIso R').hom.hom ((Scheme.ΓSpecIso R').inv.hom (m.hom x)) := by
      rw [this]; simp
    exact (Scheme.ΓSpecIso R').commRingCatIsoToRingEquiv.injective h2
  have key := germ_functionFieldMap' (Spec.map m) ⊤ trivial trivial
    ((Scheme.ΓSpecIso R).inv.hom x)
  unfold specToFF
  simp only [RingHom.comp_apply]
  refine key.trans ?_
  rw [← hnat]
  rfl

section Descent

open scoped TensorProduct

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

private instance tower_isDominant {E E' : Type u} [Field E] [Field E'] [Algebra E E']
    (ιE : k →+* E) (ιE' : k →+* E') (hj : (algebraMap E E').comp ιE = ιE') :
    IsDominant (tower f ιE ιE' _ hj) := by
  haveI := tower_surjective f ιE ιE' hj
  infer_instance

private theorem tensorIncl_injective {A : Type u} [CommRing A] [Algebra k A] {Ω : Type u}
    [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω) :
    Function.Injective (tensorIncl (A := A) L) := by
  have : (tensorIncl (A := A) L : A ⊗[k] L → A ⊗[k] Ω) =
      LinearMap.lTensor A (L.val.toLinearMap) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [this]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (Subtype.val_injective (p := (· ∈ L)))

private theorem isDominant_of_isOpenImmersion_nonempty {X Y : Scheme.{u}} [IsIntegral Y]
    (g : X ⟶ Y) [IsOpenImmersion g] [Nonempty X] : IsDominant g :=
  ⟨(g.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty g)⟩

private theorem specToFF_ne_zero (R : CommRingCat.{u}) [IsIntegral (Spec R)] {x : R}
    (hx : x ≠ 0) : specToFF R x ≠ 0 := by
  haveI : Nonempty (⊤ : (Spec R).Opens) := ⟨⟨Classical.arbitrary (Spec R), trivial⟩⟩
  intro h0
  apply hx
  have hinj : Function.Injective (specToFF R) := by
    unfold specToFF
    exact (Scheme.germToFunctionField_injective (Spec R) ⊤).comp
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.injective
  exact hinj (by rw [h0, map_zero])

/-- **Descent of rational functions to a finite level.** -/
private theorem exists_descent_functions [IsIntegral Z] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] [IsIntegral (YE f (algebraMap k Ω))]
    [∀ L : IntermediateField k Ω, IsIntegral (YE f (algebraMap k L))] {m : ℕ}
    (φ : Fin m → (YE f (algebraMap k Ω)).functionField) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ ψ : Fin m → (YE f (algebraMap k L)).functionField, ∀ i,
        functionFieldMap (tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω)
          (algebraMap_comp_tower L)) (ψ i) = φ i := by
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨U, hU, hzU⟩ := exists_isAffineOpen_mem' z
  letI := algU f U
  obtain ⟨gΩ, hgΩ, hneΩ, hΩ1, hΩ2⟩ := exists_chart f U hU Ω z hzU
  haveI := hgΩ
  haveI := hneΩ
  haveI : IsIntegral (Spec (CommRingCat.of (Γ(Z, U) ⊗[k] Ω))) :=
    isIntegral_of_isOpenImmersion gΩ
  haveI : IsDominant gΩ := isDominant_of_isOpenImmersion_nonempty gΩ
  have hbΩ : Function.Bijective (functionFieldMap gΩ) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion gΩ ⊤ ⟨hneΩ.some, trivial⟩
  choose a b hb hab using fun i => specToFF_fraction (CommRingCat.of (Γ(Z, U) ⊗[k] Ω))
    (functionFieldMap gΩ (φ i))
  obtain ⟨L, hLfin, hL⟩ := exists_finite_tensor_family (k := k) (A := Γ(Z, U))
    (Sum.elim (fun i => (a i : Γ(Z, U) ⊗[k] Ω)) (fun i => (b i : Γ(Z, U) ⊗[k] Ω)))
  choose a' ha' using fun i => hL (Sum.inl i)
  choose b' hb' using fun i => hL (Sum.inr i)
  refine ⟨L, hLfin, ?_⟩
  obtain ⟨gL, hgL, hneL, hL1, hL2⟩ := exists_chart f U hU L z hzU
  haveI := hgL
  haveI := hneL
  haveI : IsIntegral (Spec (CommRingCat.of (Γ(Z, U) ⊗[k] L))) :=
    isIntegral_of_isOpenImmersion gL
  haveI : IsDominant gL := isDominant_of_isOpenImmersion_nonempty gL
  have hbL : Function.Bijective (functionFieldMap gL) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion gL ⊤ ⟨hneL.some, trivial⟩
  have hnat := chart_natural f U hU L gL gΩ hL1 hL2 hΩ1 hΩ2
  let hm : CommRingCat.of (Γ(Z, U) ⊗[k] L) ⟶ CommRingCat.of (Γ(Z, U) ⊗[k] Ω) :=
    CommRingCat.ofHom (tensorIncl (A := Γ(Z, U)) L).toRingHom
  have hker : RingHom.ker hm.hom ≤ nilradical (Γ(Z, U) ⊗[k] L) := by
    intro x hx
    have h0 : tensorIncl (A := Γ(Z, U)) L x = 0 := hx
    have : x = 0 := tensorIncl_injective (A := Γ(Z, U)) L (h0.trans (map_zero _).symm)
    rw [this]
    exact Submodule.zero_mem _
  haveI : IsDominant (Spec.map hm) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical hm.hom).mpr hker⟩
  have hηeq : ∀ i, functionFieldMap (Spec.map hm)
      (specToFF _ (a' i) / specToFF _ (b' i)) = functionFieldMap gΩ (φ i) := by
    intro i
    have hbi : specToFF (CommRingCat.of (Γ(Z, U) ⊗[k] Ω)) (b i) ≠ 0 :=
      specToFF_ne_zero _ (hb i)
    have e1 : hm.hom (a' i) = a i := ha' i
    have e2 : hm.hom (b' i) = b i := hb' i
    rw [map_div₀, specToFF_map, specToFF_map, e1, e2]
    exact (eq_div_of_mul_eq hbi (hab i)).symm
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact (ff_descent gΩ gL (Spec.map hm)
      (tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω) (algebraMap_comp_tower L))
      hnat hbL.2 hbΩ.1 (φ i) _ (hηeq i)).choose
  · exact (ff_descent gΩ gL (Spec.map hm)
      (tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω) (algebraMap_comp_tower L))
      hnat hbL.2 hbΩ.1 (φ i) _ (hηeq i)).choose_spec

end Descent

end FunctionField

section General

open scoped TensorProduct

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- **Descent of a real linear relation to a finite subextension** (general form). -/
private theorem descent_general [PerfectField k] [IsIntegral Z] [IsNormal Z] [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    {Ω : Type u} [Field Ω] [CharZero Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    [IsIntegral (YE f (algebraMap k Ω))] [IsNormal (YE f (algebraMap k Ω))]
    [IsLocallyNoetherian (YE f (algebraMap k Ω))]
    [TopologicalSpace.NoetherianSpace (YE f (algebraMap k Ω))]
    [IsDominant (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))]
    (D' : RDivisor Z) (G' : RDivisor (YE f (algebraMap k Ω))) (hG' : 0 ≤ G') {m : ℕ}
    (r : Fin m → ℝ) (φ : Fin m → (RationalFunctions (YE f (algebraMap k Ω)))ˣ)
    (h : DivisorWithCoeffs.restrictAlong
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) D' - G' =
          ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (φ i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧
      ∃ (_ : IsIntegral (YE f (algebraMap k L))) (_ : IsNormal (YE f (algebraMap k L)))
        (_ : IsLocallyNoetherian (YE f (algebraMap k L)))
        (_ : TopologicalSpace.NoetherianSpace (YE f (algebraMap k L)))
        (_ : IsDominant (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))),
        ∃ G_L : RDivisor (YE f (algebraMap k L)), 0 ≤ G_L ∧
          ∃ ψ : Fin m → (RationalFunctions (YE f (algebraMap k L)))ˣ,
            DivisorWithCoeffs.restrictAlong
              (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) D' - G_L =
                ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i)) := by
  haveI : ∀ L : IntermediateField k Ω, IsIntegral (YE f (algebraMap k L)) := fun L =>
    isIntegral_pullback_of_isIso_globalSections f L
  obtain ⟨L, hLfin, ψ', hψ'⟩ := exists_descent_functions f (m := m)
    (fun i => rationalFunctionsEquivFunctionField (YE f (algebraMap k Ω)) (φ i : _))
  refine ⟨L, hLfin, ?_⟩
  haveI hint : IsIntegral (YE f (algebraMap k L)) :=
    isIntegral_pullback_of_isIso_globalSections f L
  haveI hnorm : IsNormal (YE f (algebraMap k L)) := isNormal_pullback_of_perfectField k L f
  haveI : LocallyOfFiniteType f := inferInstance
  haveI hlocN : IsLocallyNoetherian (YE f (algebraMap k L)) := inferInstance
  haveI : QuasiCompact f := inferInstance
  haveI : QuasiCompact (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    inferInstance
  haveI : CompactSpace (YE f (algebraMap k L)) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))))
  haveI hnoeth : TopologicalSpace.NoetherianSpace (YE f (algebraMap k L)) := by
    haveI : IsNoetherian (YE f (algebraMap k L)) := {}
    infer_instance
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k L))) := inferInstance
  haveI : Surjective (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    inferInstance
  haveI hdom : IsDominant (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    inferInstance
  refine ⟨hint, hnorm, hlocN, hnoeth, hdom, ?_⟩
  haveI : CharZero L := (RingHom.charZero_iff (algebraMap L Ω).injective).mpr inferInstance
  haveI : PerfectField L := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := k) L
  have hψne : ∀ i, ψ' i ≠ 0 := by
    intro i h0
    have h1 := hψ' i
    rw [h0, map_zero] at h1
    have h2 := (Units.map
      (rationalFunctionsEquivFunctionField (YE f (algebraMap k Ω))).toRingHom.toMonoidHom
      (φ i)).ne_zero
    exact h2 h1.symm
  let ψ : Fin m → (RationalFunctions (YE f (algebraMap k L)))ˣ := fun i =>
    Units.map
      (rationalFunctionsEquivFunctionField (YE f (algebraMap k L))).symm.toRingHom.toMonoidHom
      (Units.mk0 (ψ' i) (hψne i))
  have hψ : ∀ i, pullRF (tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω)
      (algebraMap_comp_tower L)) (ψ i) = φ i := by
    intro i
    apply Units.ext
    simp only [pullRF, ψ, Units.coe_map, Units.val_mk0, MonoidHom.coe_coe,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    simp [hψ' i]
  obtain ⟨G_L, hGL, hrel⟩ := exists_effective_of_descent
    (tower f (algebraMap k L) (algebraMap k Ω) (algebraMap L Ω) (algebraMap_comp_tower L))
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (tower_fst f _ _ _ _)
    (fun T => exists_prime_tower f _ _ (algebraMap_comp_tower L) T)
    (fun Q T hT ψ => tower_ord f (algebraMap k L) (algebraMap k Ω) (algebraMap_comp_tower L)
      Q T hT ψ)
    D' G' hG' r φ ψ hψ h
  exact ⟨G_L, hGL, ψ, hrel⟩

end General

/-- The structure morphism of the generic fibre to its Stein spectrum is proper when `π` is. -/
private theorem isProper_toSpecΓ_fiber {X U : Scheme.{u}} [IrreducibleSpace U] (π : X ⟶ U)
    [IsProper π] : IsProper (π.fiber (genericPoint U)).toSpecΓ := by
  set Z := π.fiber (genericPoint U)
  have h := (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip
  haveI : IsProper (π.fiberToSpecResidueField (genericPoint U)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) h.flip ‹_›
  have hnat := Scheme.toSpecΓ_naturality (π.fiberToSpecResidueField (genericPoint U))
  haveI : IsProper (Z.toSpecΓ ≫ Spec.map (π.fiberToSpecResidueField (genericPoint U)).appTop) := by
    rw [← hnat]
    infer_instance
  exact IsProper.of_comp Z.toSpecΓ
    (Spec.map (π.fiberToSpecResidueField (genericPoint U)).appTop)

/-- A field extension algebraic over the image of a field homomorphism is algebraic over the
source field. -/
private theorem isAlgebraic_of_range {K Ω : Type u} [Field K] [Field Ω] (ι : K →+* Ω)
    [Algebra.IsAlgebraic ι.range Ω] :
    @Algebra.IsAlgebraic K Ω _ _ ι.toAlgebra := by
  letI : Algebra K Ω := ι.toAlgebra
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ι.range) x
  obtain ⟨p', rfl⟩ := Polynomial.map_surjective ι.rangeRestrict ι.rangeRestrict_surjective p
  refine ⟨p', fun h0 => hp (by rw [h0, Polynomial.map_zero]), ?_⟩
  have key : Polynomial.aeval x (Polynomial.map ι.rangeRestrict p') =
      Polynomial.aeval x p' := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [← key]
  exact hpx

/-- **Descent of a real linear relation to a finite level.** Let `π : X ⟶ U` be dominant and
proper, `X` normal integral, `U` integral, and let `ι : K' →+* Ω` embed the Stein field into an
algebraically closed field of characteristic zero algebraic over `ι(K')`, with geometric generic
fibre `Y` and projection `q : Y ⟶ X_η`. If `q^♮ D' - G' = ∑ᵢ rᵢ div(φᵢ)` with `G' ≥ 0`, then
there is a subfield `ι(K') ⊆ L ⊆ Ω` finite over `ι(K')` such that `X_L` is a normal integral
Noetherian scheme dominating `X_η` through its projection `p`, and `p^♮ D' - G_L = ∑ᵢ rᵢ div(ψᵢ)`
for an effective `ℝ`-divisor `G_L` and rational functions `ψᵢ` of `X_L`. -/
@[mmp "lem_bfd_finite_level_descent"]
public theorem exists_subfield_finite_restrictAlong_sub_eq_sum {X U : Scheme.{u}} (π : X ⟶ U)
    [IsIntegral X] [IsNormal X] [IsIntegral U] [IsDominant π] [IsProper π]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (ι : π.steinField →+* Ω)
    [Algebra.IsAlgebraic ι.range Ω]
    [IsIntegral (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    (D' : RDivisor (π.fiber (genericPoint U))) (G' : RDivisor (π.geometricGenericFibre ι))
    (hG' : 0 ≤ G') {m : ℕ} (r : Fin m → ℝ)
    (φ : Fin m → (RationalFunctions (π.geometricGenericFibre ι))ˣ)
    (h : DivisorWithCoeffs.restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) D' -
          G' = ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (φ i))) :
    ∃ (L : Subfield Ω) (hL : ∀ x, ι x ∈ L), (ι.codRestrict L hL).Finite ∧
      ∃ (_ : IsIntegral (π.geometricGenericFibre (ι.codRestrict L hL)))
        (_ : IsNormal (π.geometricGenericFibre (ι.codRestrict L hL)))
        (_ : IsLocallyNoetherian (π.geometricGenericFibre (ι.codRestrict L hL)))
        (_ : TopologicalSpace.NoetherianSpace (π.geometricGenericFibre (ι.codRestrict L hL)))
        (_ : IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom (ι.codRestrict L hL))))),
        ∃ G_L : RDivisor (π.geometricGenericFibre (ι.codRestrict L hL)), 0 ≤ G_L ∧
          ∃ ψ : Fin m → (RationalFunctions (π.geometricGenericFibre (ι.codRestrict L hL)))ˣ,
            DivisorWithCoeffs.restrictAlong
                (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
                  (Spec.map (CommRingCat.ofHom (ι.codRestrict L hL)))) D' - G_L =
              ∑ i, r i • Divisor.toRDivisor (Mori.principalDivisor (ψ i)) := by
  haveI hZi : IsIntegral (π.fiber (genericPoint U)) := isIntegral_fiber_genericPoint π
  haveI hZn : IsNormal (π.fiber (genericPoint U)) := isNormal_fiber_genericPoint π
  haveI hZp : IsProper (π.fiber (genericPoint U)).toSpecΓ := isProper_toSpecΓ_fiber π
  letI : Field π.steinField := (isField_steinField_and_finite π).1.toField
  haveI : CharZero π.steinField := ι.charZero
  haveI : PerfectField π.steinField := PerfectField.ofCharZero
  haveI : IsIso ((Scheme.ΓSpecIso (.of π.steinField)).inv ≫
      (π.fiber (genericPoint U)).toSpecΓ.appTop) := by
    rw [Scheme.toSpecΓ_appTop]
    infer_instance
  letI : Algebra π.steinField Ω := ι.toAlgebra
  haveI : Algebra.IsAlgebraic π.steinField Ω := isAlgebraic_of_range ι
  obtain ⟨L, hfin, hint, hnorm, hloc, hnoeth, hdom, G_L, hGL, ψ, hrel⟩ :=
    descent_general (π.fiber (genericPoint U)).toSpecΓ (Ω := Ω) D' G' hG' r φ h
  exact ⟨L.toSubfield, L.algebraMap_mem, hfin, hint, hnorm, hloc, hnoeth, hdom,
    G_L, hGL, ψ, hrel⟩

end MMP.Scheme.Hom

end
