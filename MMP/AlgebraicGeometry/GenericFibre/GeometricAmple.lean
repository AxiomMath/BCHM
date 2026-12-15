module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension
public import MMP.AlgebraicGeometry.GenericFibre.Ample
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback

/-!
# Relatively ample divisors restrict to ample divisors on the geometric generic fibre

Let `π : X ⟶ U` be a dominant proper morphism from a normal integral scheme to an integral
scheme, with generic fibre `j : X_η ⟶ X` and Stein field `K' = Γ(X_η, 𝒪_{X_η})`, and let
`ι : K' → L` be a homomorphism into a field of characteristic zero, with geometric generic fibre
`q : Y = X_η ×_{K'} Spec L ⟶ X_η`. If `A` is a `π`-ample `ℝ`-Cartier divisor on `X`, then its
restriction `A_Y = q^♮ j^♮ A` is an ample `ℝ`-Cartier divisor on `Y`, that is, it is ample
relative to the structure morphism `Y ⟶ Spec L`.

Write `A = ∑ r_j A_j` with `r_j > 0` and `π`-ample Cartier divisors `A_j`. Each `j^♮ A_j` is an
ample Cartier divisor on `X_η`, and `Y ⟶ Spec L` is the base change of `X_η ⟶ Spec K'`, so
`q^* j^* 𝒪_X(A_j)` is ample on `Y`; it is the sheaf `𝒪_Y(q^♮ j^♮ A_j)` of the Cartier divisor
`q^♮ j^♮ A_j`, and `A_Y = ∑ r_j q^♮ j^♮ A_j`.

## Main results

* `Flips.IsRelativelyAmple.restrictAlong_geometricGenericFibre`: the restriction of a `π`-ample
  `ℝ`-Cartier divisor to the geometric generic fibre is ample over `Spec L`.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal complex projective varieties, with
`L = ℂ` algebraic over `ι(K')`. Here `π` is only dominant, universally closed and locally of finite
type, `L` is any field of characteristic zero (so that `K'` is perfect and the restriction `q^♮`
agrees with the pull-back of Cartier divisors), and the algebraicity of `L` over `ι(K')` is not
assumed. The restrictions `j^♮` and `q^♮` (`Mori.DivisorWithCoeffs.restrictAlong`) and ampleness
on `Y` need `X_η` and `Y` to be irreducible Noetherian schemes with `j` and `q` dominant, and `Y`
to be normal and quasi-compact; all of these hold in this setting, and they are taken as instance
hypotheses. An ample `ℝ`-Cartier divisor on `Y` is one that is ample relative to the
structure morphism `pullback.snd : Y ⟶ Spec L`.

Without algebraicity of `L` over `K'`, a prime divisor of `Y` may map to the generic point of
`X_η`; the restriction `q^♮` gives such a prime divisor the coefficient `0`, which agrees with the
pull-back of a Cartier divisor because a local equation is a unit at the generic point. The
unramifiedness of `𝒪_{X_η,P} ⟶ 𝒪_{Y,Q}` for the remaining prime divisors rests on the fact that
`K ⊗_k L` is reduced for any two field extensions `K`, `L` of a field `k` of characteristic zero,
which follows by reduction to finitely generated `L`, these being separably generated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

namespace MMP.Flips.IsRelativelyAmple

open MMP.Mori

section Reduced

private theorem isDomain_adjoin_tensor_aux {k : Type*} {F : Type*} (K : Type*) [Field k] [Field F]
    [Algebra k F] [Field K] [Algebra k K] (s : Set F)
    (hs : AlgebraicIndependent k (Subtype.val : s → F)) :
    IsDomain (Algebra.adjoin k (Set.range (Subtype.val : s → F)) ⊗[k] K) := by
  let e : Algebra.adjoin k (Set.range (Subtype.val : s → F)) ⊗[k] K ≃ₐ[k] MvPolynomial s K :=
    (Algebra.TensorProduct.congr hs.aevalEquiv.symm (AlgEquiv.refl : K ≃ₐ[k] K)).trans
      ((Algebra.TensorProduct.comm k _ _).trans
        ((MvPolynomial.algebraTensorAlgEquiv k K).restrictScalars k))
  exact e.toMulEquiv.isDomain (MvPolynomial s K)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem isDomain_intermediateField_tensor {k : Type*} {F : Type*} (K : Type*) [Field k]
    [Field F] [Algebra k F] [Field K] [Algebra k K] (s : Set F)
    (hs : AlgebraicIndependent k (Subtype.val : s → F)) :
    IsDomain (IntermediateField.adjoin k (Set.range (Subtype.val : s → F)) ⊗[k] K) := by
  set A0 := Algebra.adjoin k (Set.range (Subtype.val : s → F)) with hA0
  set T0 := IntermediateField.adjoin k (Set.range (Subtype.val : s → F)) with hT0
  haveI : IsDomain (A0 ⊗[k] K) := isDomain_adjoin_tensor_aux K s hs
  haveI : IsFractionRing A0 T0 := inferInstance
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid (A0 ⊗[k] K) (nonZeroDivisors A0))
      (T0 ⊗[A0] (A0 ⊗[k] K)) :=
    IsLocalization.tensorRight (S := A0 ⊗[k] K) T0 (nonZeroDivisors A0)
  have hinj : Function.Injective (algebraMap A0 (A0 ⊗[k] K)) :=
    Algebra.TensorProduct.includeLeft_injective (S := A0) (algebraMap k K).injective
  haveI : IsDomain (T0 ⊗[A0] (A0 ⊗[k] K)) := by
    refine IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Algebra.algebraMapSubmonoid (A0 ⊗[k] K) (nonZeroDivisors A0)) _ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (fun h => nonZeroDivisors.ne_zero ha (hinj (by simpa using h)))
  let e : T0 ⊗[A0] (A0 ⊗[k] K) ≃ₐ[T0] T0 ⊗[k] K :=
    Algebra.TensorProduct.cancelBaseChange k A0 T0 T0 K
  exact e.toMulEquiv.symm.isDomain _

private theorem isReduced_tensor_of_essFiniteType {k : Type*} {F : Type*} (K : Type*) [Field k]
    [CharZero k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [Field K] [Algebra k K] :
    IsReduced (F ⊗[k] K) := by
  obtain ⟨s, hs, hsep⟩ := (instIsSeparablyGeneratedOfPerfectFieldOfEssFiniteType k F).isSeparable
  have hD := isDomain_intermediateField_tensor K s hs.1
  rw [Subtype.range_coe] at hD
  set T0 := IntermediateField.adjoin k s with hT0
  haveI : CharZero T0 := charZero_of_injective_algebraMap (R := k) (algebraMap k T0).injective
  haveI : PerfectField T0 := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic T0 F := inferInstance
  let D := T0 ⊗[k] K
  let E := FractionRing D
  haveI : IsReduced (E ⊗[T0] F) := Algebra.TensorProduct.isReduced_of_isAlgebraic
  haveI : IsReduced (F ⊗[T0] E) :=
    isReduced_of_injective (Algebra.TensorProduct.comm T0 F E).toRingEquiv.toRingHom
      (Algebra.TensorProduct.comm T0 F E).injective
  let g : D →ₐ[T0] E := IsScalarTower.toAlgHom T0 D E
  have hg : Function.Injective g := IsFractionRing.injective D E
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id T0 F) g) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) g.toLinearMap hg
  haveI : IsReduced (F ⊗[T0] D) := isReduced_of_injective _ hinj
  let e : F ⊗[T0] (T0 ⊗[k] K) ≃ₐ[F] F ⊗[k] K :=
    Algebra.TensorProduct.cancelBaseChange k T0 F F K
  exact isReduced_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective

/-- Over a field `k` of characteristic zero, the tensor product `K ⊗[k] L` of two field extensions
is reduced. -/
private theorem isReduced_tensor_of_charZero {k : Type*} {K : Type*} {L : Type*} [Field k]
    [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L] : IsReduced (K ⊗[k] L) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  let F := FractionRing B
  haveI : Algebra.EssFiniteType k F :=
    haveI : Algebra.EssFiniteType B F :=
      Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors B)
    Algebra.EssFiniteType.comp k B F
  haveI : IsReduced (F ⊗[k] K) := isReduced_tensor_of_essFiniteType K
  haveI : IsReduced (K ⊗[k] F) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k K F).toRingEquiv.toRingHom
      (Algebra.TensorProduct.comm k K F).injective
  let g : B →ₐ[k] F := IsScalarTower.toAlgHom k B F
  have hg : Function.Injective g := IsFractionRing.injective B F
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k K) g) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) g.toLinearMap hg
  exact isReduced_of_injective _ hinj

end Reduced

section Orders

/-- The base change `Z ×_{Spec k} Spec L`. -/
private noncomputable abbrev bc {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- The projection `Z ×_{Spec k} Spec L ⟶ Z`. -/
private noncomputable abbrev bcFst {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : bc L f ⟶ Z :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- Let `k` be a field of characteristic zero, `L` an extension of `k`, `Z` a normal integral
`k`-scheme with `Z_L = Z ×_{Spec k} Spec L` normal, integral and locally Noetherian, and
`θ : Z_L ⟶ Z` the projection. If `Q` is a prime divisor of `Z_L` and `P` the prime divisor of `Z`
with generic point `θ(ξ_Q)`, then `ord_Q(θ^* φ) = ord_P(φ)` for every nonzero rational function
`φ` of `Z`. -/
private theorem ord_map_pullback_fst_genericPoint' {k L : Type u} [Field k] [CharZero k]
    [Field L] [Algebra k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    [IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    [IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    (Q : MMP.Mori.PrimeDivisor (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))))
    (P : MMP.Mori.PrimeDivisor Z)
    (hP : P.genericPoint =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint)
    (φ : (RationalFunctions Z)ˣ) :
    Q.ord (Units.map
      ((rationalFunctionsEquivFunctionField
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).symm.toRingHom.comp
        ((functionFieldMap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).comp
          (rationalFunctionsEquivFunctionField Z).toRingHom)).toMonoidHom φ) = P.ord φ := by
  have key := (bcFst L f).ord_functionFieldMap_of_isReduced Q P hP
    (isReduced_quotient_stalkMap_pullback_fst_of_forall
      (fun _ _ _ => isReduced_tensor_of_charZero) f Q.genericPoint)
    (rationalFunctionsEquivFunctionField Z φ)
  rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P]
  simpa using key

end Orders

section Coheight

/-- A map of preorders with the lifting property cannot increase the coheight beyond one: if
the image of `y` has coheight at least two then so has `y`. -/
private theorem two_le_coheight_of_lift {α β : Type*} [Preorder α] [Preorder β] (θ : α → β)
    (hlift : ∀ a b, θ a < b → ∃ a', a < a' ∧ θ a' = b) (y : α)
    (h : (2 : ℕ∞) ≤ Order.coheight (θ y)) : (2 : ℕ∞) ≤ Order.coheight y := by
  obtain ⟨p, hp, hl⟩ := Order.exists_series_of_le_coheight (θ y) (n := 2) (by exact_mod_cast h)
  have h01 : θ y < p ⟨1, by omega⟩ := by
    have h0 : p ⟨0, by omega⟩ = θ y := hp
    rw [← h0]
    exact p.step ⟨0, by omega⟩
  have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.step ⟨1, by omega⟩
  obtain ⟨a1, hya1, ha1⟩ := hlift y _ h01
  obtain ⟨a2, ha12, ha2⟩ := hlift a1 (p ⟨2, by omega⟩) (by rw [ha1]; exact h12)
  have h1 := Order.coheight_add_one_le hya1
  have h2 := Order.coheight_add_one_le ha12
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ Order.coheight a2 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ Order.coheight a1 + 1 := by gcongr
    _ ≤ Order.coheight y := h1

private theorem lt_of_le_of_ne_scheme {X : Scheme.{u}} {x y : X} (h : x ≤ y) (hne : x ≠ y) :
    x < y :=
  lt_of_le_not_ge h fun h' => hne
    ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp h)).eq

/-- The image in `Z` of the generic point of a prime divisor of `Z ×_{Spec k} Spec L` has
coheight at most one: `Z ×_{Spec k} Spec L ⟶ Z` is flat, hence generalizing. -/
private theorem coheight_bcFst_genericPoint_le_one {k L : Type u} [Field k] [Field L]
    [Algebra k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (Q : MMP.Mori.PrimeDivisor (bc L f)) :
    Order.coheight (bcFst L f Q.genericPoint) ≤ 1 := by
  have hflat0 : Flat (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    show (algebraMap k L).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  haveI : Flat (bcFst L f) := inferInstanceAs
    (Flat (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))))
  have hlift : ∀ (a : bc L f) (b : Z), bcFst L f a < b → ∃ a', a < a' ∧ bcFst L f a' = b := by
    intro a b hab
    obtain ⟨a', ha', rfl⟩ := Flat.generalizingMap (bcFst L f)
      (Scheme.le_iff_specializes.mp hab.le : b ⤳ bcFst L f a)
    exact ⟨a', lt_of_le_of_ne_scheme (Scheme.le_iff_specializes.mpr ha')
      fun h => hab.ne (by rw [h]), rfl⟩
  by_contra hcon
  have h2 : (2 : ℕ∞) ≤ Order.coheight (bcFst L f Q.genericPoint) := by
    have := Order.add_one_le_of_lt (not_le.mp hcon)
    simpa [one_add_one_eq_two] using this
  have := two_le_coheight_of_lift (bcFst L f) hlift _ h2
  rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at this
  exact absurd this (by decide)

/-- A unit of the stalk at the generic point of a prime divisor has order zero. -/
private theorem ord_algebraMap_of_isUnit' {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (Γ : MMP.Mori.PrimeDivisor X)
    (u : X.presheaf.stalk Γ.genericPoint) (hu : IsUnit u) :
    X.ord (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField u) Γ.genericPoint = 0 := by
  have := Γ.isDiscreteValuationRing_localRing
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one Γ.coheight_genericPoint]
  have h : X.ordHom Γ.genericPoint Γ.coheight_genericPoint
      (algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField u) = 1 :=
    Ring.ordFrac_of_isUnit hu
  rw [h]
  rfl

/-- If the generic point of a prime divisor `E` maps to the generic point of `Z`, then the
pull-back of any nonzero rational function of `Z` has order zero along `E`. -/
private theorem ord_functionFieldMap_eq_zero_of_map_genericPoint {Z Y : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (θ : Y ⟶ Z) [IsDominant θ] (E : MMP.Mori.PrimeDivisor Y)
    (h : θ E.genericPoint = genericPoint Z) {g : Z.functionField} (hg : g ≠ 0) :
    Y.ord (functionFieldMap θ g) E.genericPoint = 0 := by
  have hsp : θ E.genericPoint ⤳ genericPoint Z := h ▸ specializes_rfl
  have hu : IsUnit (g : Z.presheaf.stalk (genericPoint Z)) := isUnit_iff_ne_zero.mpr hg
  have key := MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes θ hsp
    (g : Z.presheaf.stalk (genericPoint Z))
  have hg' : @algebraMap _ Z.functionField _ _ (stalkFunctionFieldAlgebra Z (genericPoint Z))
      (g : Z.presheaf.stalk (genericPoint Z)) = g := by
    rw [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have key2 : functionFieldMap θ g = algebraMap (Y.presheaf.stalk E.genericPoint)
      Y.functionField ((θ.stalkMap E.genericPoint).hom
        ((Z.presheaf.stalkSpecializes hsp).hom (g : Z.presheaf.stalk (genericPoint Z)))) :=
    (congrArg (functionFieldMap θ) hg').symm.trans key
  rw [key2]
  exact ord_algebraMap_of_isUnit' E _ ((hu.map (Z.presheaf.stalkSpecializes hsp).hom).map
    (θ.stalkMap E.genericPoint).hom)

/-- **The coefficients of the restriction along `Z ×_{Spec k} Spec L ⟶ Z`.** If `φ` is a local
equation of the divisor `D` on an open `V ⊆ Z` and `E` is a prime divisor of `Z_L` with
`θ(ξ_E) ∈ V`, then the coefficient of `θ^♮ D` along `E` is the order along `E` of the pull-back
of `φ`. -/
private theorem coeff_restrictAlong_bcFst {k L : Type u} [Field k] [CharZero k] [Field L]
    [Algebra k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral (bc L f)] [IsLocallyNoetherian (bc L f)] [IsNormal (bc L f)]
    [NoetherianSpace (bc L f)] {D : Divisor Z} {V : Z.Opens} {φ : (RationalFunctions Z)ˣ}
    (hφ : D.IsLocalEquation V φ) (E : MMP.Mori.PrimeDivisor (bc L f))
    (hE : bcFst L f E.genericPoint ∈ V) :
    (D.restrictAlong (bcFst L f)).coeff E = E.ord (Units.map
      ((rationalFunctionsEquivFunctionField
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).symm.toRingHom.comp
        ((functionFieldMap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).comp
          (rationalFunctionsEquivFunctionField Z).toRingHom)).toMonoidHom φ) := by
  classical
  by_cases hc : Order.coheight (bcFst L f E.genericPoint) = 1
  · set P' : MMP.Mori.PrimeDivisor Z := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc
      with hP'def
    have hP' : P'.genericPoint = bcFst L f E.genericPoint :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc
    rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe,
      dif_pos hc]
    have hP'V : (P'.support ∩ (V : Set Z)).Nonempty :=
      (P'.genericPoint_mem_iff V).mp (by rw [hP']; exact hE)
    rw [hφ P' hP'V]
    exact (ord_map_pullback_fst_genericPoint' f E P' hP' φ).symm
  · have h1 := coheight_bcFst_genericPoint_le_one f E
    have h0 : Order.coheight (bcFst L f E.genericPoint) = 0 := by
      rcases h1.lt_or_eq with h | h
      · exact Order.lt_one_iff.mp h
      · exact absurd h hc
    have hgen : bcFst L f E.genericPoint = genericPoint Z :=
      (Specializes.antisymm (Order.coheight_eq_zero.mp h0 (genericPoint_specializes _))
        (genericPoint_specializes _)).eq
    rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe,
      dif_neg hc,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' E]
    have hne : (rationalFunctionsEquivFunctionField Z (φ : RationalFunctions Z)) ≠ 0 :=
      (φ.isUnit.map (rationalFunctionsEquivFunctionField Z)).ne_zero
    have := ord_functionFieldMap_eq_zero_of_map_genericPoint (bcFst L f) E hgen hne
    simpa using this.symm

/-- **Cartier divisors restrict to Cartier divisors along `Z ×_{Spec k} Spec L ⟶ Z`.** The
restriction `θ^♮ D` of a Cartier divisor `D` on `Z` is Cartier, and
`𝒪_{Z_L}(θ^♮ D) ≅ θ^* 𝒪_Z(D)`. -/
private theorem exists_isCartier_nonempty_iso_restrictAlong_bcFst {k L : Type u} [Field k]
    [CharZero k] [Field L] [Algebra k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral (bc L f)] [IsLocallyNoetherian (bc L f)] [IsNormal (bc L f)]
    [NoetherianSpace (bc L f)] [CompactSpace (bc L f)] {D : Divisor Z} (hD : D.IsCartier) :
    ∃ _ : Divisor.IsCartier (D.restrictAlong (bcFst L f)),
      Nonempty (Divisor.divisorialSheaf (D.restrictAlong (bcFst L f)) ≅
        (Scheme.Modules.pullback (bcFst L f)).obj D.divisorialSheaf) := by
  classical
  have hB' := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (bcFst L f) D
  have hpb : MMP.Mori.Divisor.IsPullback (bcFst L f) D hB' (D.restrictAlong (bcFst L f)) := by
    refine MMP.Mori.Divisor.IsPullback.of_forall_exists fun E => ?_
    obtain ⟨V, hV, φ, hφ⟩ := hD (bcFst L f E.genericPoint)
    have hE : (E.support ∩ ((bcFst L f ⁻¹ᵁ V : TopologicalSpace.Opens _) : Set _)).Nonempty :=
      (E.genericPoint_mem_iff _).mp hV
    refine ⟨V, φ, hφ, hE, ?_⟩
    rw [coeff_restrictAlong_bcFst f hφ E hV]
    have hp := MMP.Mori.Divisor.isPullback_principalDivisor_functionFieldMap (bcFst L f) φ
    have hE0 : (E.support ∩ ((bcFst L f ⁻¹ᵁ ⊤ : TopologicalSpace.Opens _) : Set _)).Nonempty :=
      (E.genericPoint_mem_iff _).mp trivial
    have h5 := hp ⊤ φ (MMP.Mori.Divisor.isLocalEquation_principalDivisor φ ⊤) E hE0
    have hZ := E.map_componentGenericPoint_mem _ hE
    have hW := MMP.Mori.mem_pointComponent
      ((bcFst L f) (MMP.Mori.componentGenericPoint _ E.component))
    obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hB' _) hW
    rw [MMP.Mori.pullbackComponent_eq hB' hφ hZ hW a ha]
    rw [MMP.Mori.pullbackComponent_eq _ (MMP.Mori.Divisor.isLocalEquation_principalDivisor φ ⊤)
      (by trivial) hW a ha] at h5
    exact h5
  have heq := MMP.Mori.Divisor.IsPullback.pullback_eq hD hpb
  rw [← heq]
  exact ⟨hD.isCartier_pullback _ hB',
    MMP.Mori.Divisor.nonempty_divisorialSheaf_pullback_iso hD (bcFst L f) hB'⟩

/-- **Base change of an ample Cartier divisor.** If `D` is an ample Cartier divisor on a scheme `Z`
over a field `k`, then its restriction `θ^♮ D` along `θ : Z ×_{Spec k} Spec L ⟶ Z` is an ample
Cartier divisor, that is, `Spec L`-ample. -/
private theorem isRelativelyAmpleCartier_restrictAlong_bcFst {k L : Type u} [Field k]
    [CharZero k] [Field L] [Algebra k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral (bc L f)] [IsLocallyNoetherian (bc L f)] [IsNormal (bc L f)]
    [NoetherianSpace (bc L f)] [CompactSpace (bc L f)] {D : Divisor Z} (hD : D.IsCartier)
    (hA : Divisor.IsAmple D hD) :
    MMP.Flips.IsRelativelyAmpleCartier
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L))))
      (D.restrictAlong (bcFst L f)) := by
  obtain ⟨hC, ⟨e⟩⟩ := exists_isCartier_nonempty_iso_restrictAlong_bcFst (L := L) f hD
  refine ⟨hC, ?_⟩
  haveI := hC.isInvertibleModule_divisorialSheaf
  haveI := hD.isInvertibleModule_divisorialSheaf
  haveI := MMP.Fourfold.isInvertibleModule_pullback (bcFst L f) D.divisorialSheaf
  have hrel : Stacks.RelativeAmple.IsRelativelyAmple f D.divisorialSheaf :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f _).mpr hA
  have hsq : IsPullback (bcFst L f)
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) f
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    IsPullback.of_hasPullback _ _
  have h2 := Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback hsq _ hrel
  have h3 := (Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _
    ((AlgebraicGeometry.GrothendieckExistence.modulePullbackIsoPullback
      (bcFst L f)).app D.divisorialSheaf)).mp h2
  have h4 := (Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mpr h3
  intro U hU
  exact h4.isAmple_preimage _ _ U hU

end Coheight

section Linear

variable {Y Z : Scheme.{u}} [NoetherianSpace Y] [IrreducibleSpace Y] (q : Y ⟶ Z) [IsDominant q]

open scoped Classical in
private theorem coeff_restrictAlong_aux {R : Type*} [Zero R] (D : DivisorWithCoeffs R Z)
    (Q : MMP.Mori.PrimeDivisor Y) :
    (D.restrictAlong q).coeff Q =
      if hQ : Order.coheight (q Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add_aux (D D' : RDivisor Z) :
    (D + D').restrictAlong q = D.restrictAlong q + D'.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong_aux, coeff_restrictAlong_aux,
    coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_smul_aux (r : ℝ) (D : RDivisor Z) :
    (r • D).restrictAlong q = r • D.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor_aux (L : Divisor Z) :
    (Divisor.toRDivisor L).restrictAlong q = Divisor.toRDivisor (L.restrictAlong q) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

/-- Restriction along `q` as an `ℝ`-linear map. -/
private noncomputable def restrictLinAux : RDivisor Z →ₗ[ℝ] RDivisor Y where
  toFun D := D.restrictAlong q
  map_add' := restrictAlong_add_aux q
  map_smul' := restrictAlong_smul_aux q

/-- Restriction along `q` carries `∑ r_j L_j` to `∑ r_j (L_j|_q)`. -/
private theorem restrictAlong_sum_smul_toRDivisor {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Z) :
    (∑ j, r j • Divisor.toRDivisor (L j)).restrictAlong q =
      ∑ j, r j • Divisor.toRDivisor ((L j).restrictAlong q) := by
  change restrictLinAux q (∑ j, r j • Divisor.toRDivisor (L j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change r j • (Divisor.toRDivisor (L j)).restrictAlong q = _
  rw [restrictAlong_toRDivisor_aux]

end Linear

attribute [local instance] MMP.Scheme.Hom.isNormal_fiber_genericPoint

/-- The restriction `A_Y = q^♮ j^♮ A` of a `π`-ample `ℝ`-Cartier divisor `A` to the geometric
generic fibre `q : Y ⟶ X_η` of `π : X ⟶ U` along `ι : K' → L` (`j : X_η ⟶ X` the generic fibre)
is an ample `ℝ`-Cartier divisor on `Y`, i.e. ample relative to `Y ⟶ Spec L`. -/
@[mmp "lem_bfd_geometric_generic_fibre_ample"]
public theorem restrictAlong_geometricGenericFibre {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral U] {π : X ⟶ U}
    [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π]
    [NoetherianSpace (π.fiber (genericPoint U))] [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsDominant (π.fiberι (genericPoint U))]
    {L : Type u} [Field L] [CharZero L] (ι : π.steinField →+* L)
    [NoetherianSpace (π.geometricGenericFibre ι)] [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [CompactSpace (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    {A : RDivisor X} (hA : MMP.Flips.IsRelativelyAmple π A) :
    MMP.Flips.IsRelativelyAmple
      (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) A)) := by
  classical
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := by
    have hsq : IsPullback (π.fiberι (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
        π (U.fromSpecResidueField (genericPoint U)) := IsPullback.of_hasPullback _ _
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq ‹_›
    exact LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField (genericPoint U))
  haveI : IsNoetherian (π.fiber (genericPoint U)) := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsIntegral (π.geometricGenericFibre ι) := by
    haveI : ∀ x : π.geometricGenericFibre ι, _root_.IsReduced
        ((π.geometricGenericFibre ι).presheaf.stalk x) := fun x => by
      haveI := IsNormal.stalk_isDomain (X := π.geometricGenericFibre ι) x
      infer_instance
    haveI : AlgebraicGeometry.IsReduced (π.geometricGenericFibre ι) :=
      isReduced_of_isReduced_stalk (π.geometricGenericFibre ι)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  letI : Field π.steinField := hK.toField
  letI : Algebra π.steinField L := ι.toAlgebra
  haveI : CharZero π.steinField := ι.charZero
  obtain ⟨m, r, Lj, hm, hr, hL, rfl⟩ := hA
  rw [restrictAlong_sum_smul_toRDivisor (π.fiberι (genericPoint U)) r Lj,
    restrictAlong_sum_smul_toRDivisor
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) r
      (fun j => (Lj j).restrictAlong (π.fiberι (genericPoint U)))]
  refine ⟨m, r, fun j => ((Lj j).restrictAlong (π.fiberι (genericPoint U))).restrictAlong
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))),
    hm, hr, fun j => ?_, rfl⟩
  obtain ⟨hCj, hAj⟩ :=
    MMP.Flips.IsRelativelyAmpleCartier.exists_isAmple_restrictAlong_fiberι (hL j)
  exact isRelativelyAmpleCartier_restrictAlong_bcFst (k := π.steinField) (L := L)
    (π.fiber (genericPoint U)).toSpecΓ hCj hAj

end MMP.Flips.IsRelativelyAmple
