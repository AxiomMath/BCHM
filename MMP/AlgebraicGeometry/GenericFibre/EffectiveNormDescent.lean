module
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionOrders
public import MMP.AlgebraicGeometry.GenericFibre.NormPrincipalDivisor

/-!
# Descent of an effective representative by norms

Let `π : X ⟶ U` be a dominant morphism, universally closed and locally of finite type, from an
integral scheme to an irreducible scheme with generic point `η`, let `X_η` be its generic fibre
and `K' = Γ(X_η, 𝒪_{X_η})` its Stein field, which is a field finite over `κ(η)`. Let `L` be a
field of characteristic zero, finite over `K'` through `ι : K' → L`, let
`X_L = X_η ×_{Spec K', ι} Spec L` and `p : X_L ⟶ X_η` the projection.

If `D'` is an `ℝ`-divisor on `X_η` whose restriction `p^♮ D'` is `ℝ`-linearly equivalent to an
effective `ℝ`-divisor `G_L`, say `p^♮ D' - G_L = ∑ᵢ rᵢ div(ψᵢ)` with `ψᵢ ∈ L(X_L)^*`, then `D'`
itself is `ℝ`-linearly equivalent to an effective `ℝ`-divisor: there are `B' ≥ 0` on `X_η`,
real numbers `sᵢ` and rational functions `χᵢ` of `X_η` with `D' - B' = ∑ᵢ sᵢ div(χᵢ)`.

The proof applies the push-forward `p_*` along the finite, locally free morphism `p` of degree
`d = [L : K']`: `p_* p^♮ D' = d D'` because `p` is unramified in codimension one, and
`p_* div(ψᵢ) = div(N(ψᵢ))` for the norm `N` of `L(X_L) / K'(X_η)`. One takes `B' = d⁻¹ p_* G_L`,
`sᵢ = rᵢ / d` and `χᵢ = N(ψᵢ)`.

## Main results

* `Scheme.Hom.exists_nonneg_sub_eq_sum_of_restrictAlong_geometricGenericFibre`: if `p^♮ D'` is
  `ℝ`-linearly equivalent to an effective `ℝ`-divisor on `X_L`, then `D'` is `ℝ`-linearly
  equivalent to an effective `ℝ`-divisor on `X_η`.

## Implementation notes

The statement in [BCHM] takes `π` a surjective projective morphism of normal complex projective
varieties, `ι : K' → ℂ` with `ℂ` algebraic over `ι(K')`, and `L` an intermediate field
`ι(K') ⊆ L ⊆ ℂ` of finite degree over `ι(K')`. Here `L` is an arbitrary field of characteristic
zero with a ring homomorphism `ι : K' → L` that is finite (`RingHom.Finite`), and
`X_L = π.geometricGenericFibre ι`; an intermediate field of `ℂ` is the case where `ι` is the
corestriction of the embedding. Characteristic zero makes `K'` perfect, so that `p` is
unramified in codimension one. Projectivity of `π` is weakened, as in
`Scheme.Hom.isField_steinField_and_finite`, to universally closed and locally of finite type.

The restriction `p^♮` and the principal divisors on `X_η` and on `X_L` need these schemes to be
Noetherian and normal, and `X_L` to be irreducible with `p` dominant; each of these holds in this
setting, and they are taken as instance hypotheses. In [BCHM] the `χᵢ` lie in `ℂ(X)`; here they
are rational functions of `X_η`, which the inclusion of the generic fibre identifies with the
function field of `X`. The rational functions `ψᵢ` and `χᵢ` are indexed by the same `Fin m`.

The identity `p_* p^♮ D' = d D'` is used coefficientwise, in the form that the residue degrees of
the prime divisors of `X_L` over a prime divisor `P` of `X_η` add up to the degree `d` of the
extension of function fields. This follows from the norm formula `Mori.coeff_principalDivisor_norm`
applied to the pull-back of a function of order one along `P`, since `p` is unramified in
codimension one; here `d` is the degree of the extension of function fields `K'(X_η) ⊆ L(X_L)`,
which equals `[L : K']`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

open MMP.Mori

section Core

/-- The base change `Z ×_{Spec k} Spec L`. -/
private noncomputable abbrev bcL {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- The projection `Z ×_{Spec k} Spec L ⟶ Z`. -/
private noncomputable abbrev bcPr {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : bcL L f ⟶ Z :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- Along a prime divisor of an integral normal scheme there is a rational function of order
one. -/
private theorem exists_ord_eq_one' {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (P : Mori.PrimeDivisor Y) :
    ∃ f : Y.functionField, f ≠ 0 ∧ Y.ord f P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  have hne : algebraMap P.localRing Y.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  refine ⟨_, hne, ?_⟩
  rw [Scheme.ord_eq_iff P.coheight_genericPoint hne]
  exact Ring.ordFrac_irreducible (R := Y.presheaf.stalk P.genericPoint) hϖ

private theorem isFinite_bcPr {k L : Type u} [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : IsFinite (bcPr L f) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

private theorem surjective_bcPr {k L : Type u} [Field k] [Field L] [Algebra k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : Surjective (bcPr L f) := by
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    surjective_SpecMap_algebraMap
  infer_instance

/-- For a prime divisor `P`, the residue degrees of the prime divisors over `P` add up to the
degree of the extension of function fields. -/
private theorem sum_residueDegree {k L : Type u} [Field k] [PerfectField k] [Field L]
    [Algebra k L] [Module.Finite k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsIntegral (bcL L f)] [IsLocallyNoetherian (bcL L f)] [CompactSpace (bcL L f)]
    [IsNormal (bcL L f)] (P : Mori.PrimeDivisor Z) :
    haveI := surjective_bcPr (L := L) f
    letI := functionFieldMapAlgebra (bcPr L f)
    ∑ᶠ Q : {Q : Mori.PrimeDivisor (bcL L f) // bcPr L f Q.genericPoint = P.genericPoint},
      ((bcPr L f).residueDegree Q.1.genericPoint : ℤ) =
        (Module.finrank Z.functionField (bcL L f).functionField : ℤ) := by
  haveI := isFinite_bcPr (L := L) f
  haveI := surjective_bcPr (L := L) f
  haveI : Algebra.IsAlgebraic k L := inferInstance
  obtain ⟨g, hg0, hg⟩ := exists_ord_eq_one' P
  letI := functionFieldMapAlgebra (bcPr L f)
  set u : Z.functionFieldˣ := Units.mk0 g hg0 with hu
  set φ : (RationalFunctions Z)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom u with hφ
  set ψ : (bcL L f).functionFieldˣ :=
    Units.map (functionFieldMap (bcPr L f)).toMonoidHom u with hψ
  have key := coeff_principalDivisor_norm f (bcPr L f) ψ P
  have hL : (principalDivisor (Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom
      (Units.map (Algebra.norm Z.functionField) ψ))).coeff P =
      (Module.finrank Z.functionField (bcL L f).functionField : ℤ) := by
    have h1 : Units.map (Algebra.norm Z.functionField) ψ = u ^ Module.finrank Z.functionField
        (bcL L f).functionField := by
      ext
      exact Algebra.norm_algebraMap (R := Z.functionField) (S := (bcL L f).functionField) g
    rw [coeff_principalDivisor, PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField, h1]
    have h2 : ((Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom
        (u ^ Module.finrank Z.functionField (bcL L f).functionField) : (RationalFunctions Z)ˣ) :
        RationalFunctions Z) = (rationalFunctionsEquivFunctionField Z).symm
          (g ^ Module.finrank Z.functionField (bcL L f).functionField) := by
      simp [hu]
    rw [h2, RingEquiv.apply_symm_apply, Scheme.ord_pow hg0, hg]
    simp
  have hR : ∀ Q : {Q : Mori.PrimeDivisor (bcL L f) // bcPr L f Q.genericPoint = P.genericPoint},
      (principalDivisor (Units.map (rationalFunctionsEquivFunctionField (bcL L f)).symm.toMonoidHom
        ψ)).coeff Q.1 = 1 := by
    intro Q
    have hφ1 : P.ord φ = 1 := by
      rw [PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField]
      have : (φ : RationalFunctions Z) = (rationalFunctionsEquivFunctionField Z).symm g := by
        simp [hφ, hu]
      rw [this, RingEquiv.apply_symm_apply, hg]
    have h3 := PrimeDivisor.ord_map_pullback_fst_genericPoint f Q.1 P Q.2.symm φ
    rw [hφ1] at h3
    rw [coeff_principalDivisor, ← h3]
    congr 1
    ext
    simp [hφ, hψ, hu]
  rw [hL] at key
  refine Eq.trans (finsum_congr fun Q => ?_) key.symm
  rw [hR Q, mul_one]

/-- The prime divisors of `Z_L` lying over a given prime divisor of `Z` form a finite set. -/
private theorem finite_fibre {k L : Type u} [Field k] [Field L] [Algebra k L] [Module.Finite k L]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (P : Mori.PrimeDivisor Z) :
    Finite {Q : Mori.PrimeDivisor (bcL L f) // bcPr L f Q.genericPoint = P.genericPoint} := by
  haveI := isFinite_bcPr (L := L) f
  have h := Scheme.Hom.finite_preimage_singleton (bcPr L f) P.genericPoint
  haveI := h.to_subtype
  refine Finite.of_injective
    (fun Q => (⟨Q.1.genericPoint, Q.2⟩ : (bcPr L f) ⁻¹' {P.genericPoint}))
    fun _ _ hab => Subtype.ext (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (congrArg Subtype.val hab))

/-- The coefficient of a restriction `f^♮ D` at a prime divisor `Q` lying over `P` is that of
`D` at `P`. -/
private theorem coeff_restrictAlong_of_eq {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f] (D : RDivisor Y)
    (Q : Mori.PrimeDivisor X) (P : Mori.PrimeDivisor Y)
    (h : f Q.genericPoint = P.genericPoint) :
    (DivisorWithCoeffs.restrictAlong f D).coeff Q = D.coeff P := by
  have hc : Order.coheight (f Q.genericPoint) = 1 := h ▸ P.coheight_genericPoint
  have hP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans h)
  rw [DivisorWithCoeffs.coeff_apply]
  simp only [DivisorWithCoeffs.restrictAlong, Finsupp.ofSupportFinite_coe, dif_pos hc]
  rw [hP]

/-- The coefficientwise bookkeeping of `p_* (p^♮ D' - G) = ∑ᵢ rᵢ p_* div(ψᵢ)`. -/
private theorem mul_sub_sum_eq_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (dg : ι → ℝ)
    (d D : ℝ) (g : ι → ℝ) (r : κ → ℝ) (ψ : ι → κ → ℝ) (χ : κ → ℝ) (hsum : ∑ q, dg q = d)
    (hQ : ∀ q, D - g q = ∑ i, r i * ψ q i) (hχ : ∀ i, χ i = ∑ q, dg q * ψ q i) :
    d * D - ∑ q, dg q * g q = ∑ i, r i * χ i := by
  calc d * D - ∑ q, dg q * g q = ∑ q, dg q * (D - g q) := by
        rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ q, dg q * ∑ i, r i * ψ q i := Finset.sum_congr rfl fun q _ => by rw [hQ q]
    _ = ∑ i, r i * ∑ q, dg q * ψ q i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ i, r i * χ i := Finset.sum_congr rfl fun i _ => by rw [hχ i]

/-- The descent statement over a perfect base field `k`, for a finite extension `L` of `k`. -/
private theorem core {k L : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]
    [Module.Finite k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsIntegral (bcL L f)] [IsLocallyNoetherian (bcL L f)] [CompactSpace (bcL L f)]
    [IsNormal (bcL L f)] [TopologicalSpace.NoetherianSpace (bcL L f)]
    [IsDominant (bcPr L f)]
    (D' : RDivisor Z) (G : RDivisor (bcL L f)) (hG : 0 ≤ G) {m : ℕ} (r : Fin m → ℝ)
    (ψ : Fin m → (RationalFunctions (bcL L f))ˣ)
    (h : DivisorWithCoeffs.restrictAlong (bcPr L f) D' - G =
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (ψ i))) :
    ∃ B' : RDivisor Z, 0 ≤ B' ∧ ∃ (s : Fin m → ℝ) (χ : Fin m → (RationalFunctions Z)ˣ),
      D' - B' = ∑ i, s i • Divisor.toRDivisor (principalDivisor (χ i)) := by
  classical
  haveI := isFinite_bcPr (L := L) f
  haveI := surjective_bcPr (L := L) f
  letI := functionFieldMapAlgebra (bcPr L f)
  haveI : Module.Finite Z.functionField (bcL L f).functionField :=
    finite_functionField_of_isFinite (bcPr L f)
  set d : ℕ := Module.finrank Z.functionField (bcL L f).functionField with hd
  have hdpos : 0 < d := Module.finrank_pos
  have hdR : (d : ℝ) ≠ 0 := by positivity
  letI hfin : ∀ P : Mori.PrimeDivisor Z,
      Fintype {Q : Mori.PrimeDivisor (bcL L f) // bcPr L f Q.genericPoint = P.genericPoint} :=
    fun P => haveI := finite_fibre (L := L) f P; Fintype.ofFinite _
  let c : Mori.PrimeDivisor Z → ℝ := fun P =>
    (d : ℝ)⁻¹ * ∑ Q : {Q : Mori.PrimeDivisor (bcL L f) //
        bcPr L f Q.genericPoint = P.genericPoint},
      ((bcPr L f).residueDegree Q.1.genericPoint : ℝ) * G.coeff Q.1
  have hsupp : (Function.support c).Finite := by
    refine (G.support.finite_toSet.biUnion
      (t := fun Q => {P : Mori.PrimeDivisor Z | P.genericPoint = bcPr L f Q.genericPoint})
      (fun Q _ => ?_)).subset ?_
    · exact Set.Subsingleton.finite fun a ha b hb =>
        AlgebraicGeometry.PrimeDivisor.genericPoint_injective (ha.trans hb.symm)
    · intro P hP
      have hne := right_ne_zero_of_mul hP
      obtain ⟨Q, -, hQ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hGQ : G.coeff Q.1 ≠ 0 := right_ne_zero_of_mul hQ
      exact Set.mem_biUnion (x := Q.1) (Finsupp.mem_support_iff.mpr hGQ) Q.2.symm
  let B' : RDivisor Z := Finsupp.ofSupportFinite c hsupp
  have hB'c : ∀ P, B'.coeff P = c P := fun P => rfl
  have hB'0 : 0 ≤ B' := by
    refine Finsupp.le_def.mpr fun P => ?_
    have := hB'c P
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.coe_zero, Pi.zero_apply, this]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun Q _ => ?_)
    have hGQ := Finsupp.le_def.mp hG Q.1
    rw [Finsupp.coe_zero, Pi.zero_apply] at hGQ
    exact mul_nonneg (Nat.cast_nonneg _) hGQ
  let χ : Fin m → (RationalFunctions Z)ˣ := fun i =>
    Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom
      (Units.map (Algebra.norm Z.functionField)
        (Units.map (rationalFunctionsEquivFunctionField (bcL L f)).toMonoidHom (ψ i)))
  refine ⟨B', hB'0, fun i => r i / d, χ, ?_⟩
  ext P
  set dg : {Q : Mori.PrimeDivisor (bcL L f) // bcPr L f Q.genericPoint = P.genericPoint} → ℝ :=
    fun Q => ((bcPr L f).residueDegree Q.1.genericPoint : ℝ) with hdg
  have hsum : ∑ Q, dg Q = d := by
    have h1 := sum_residueDegree (L := L) f P
    rw [finsum_eq_sum_of_fintype] at h1
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h2
    exact h2
  have hcoefP : ∀ i, (((principalDivisor (χ i)).coeff P : ℤ) : ℝ) =
      ∑ Q, dg Q * (((principalDivisor (ψ i)).coeff Q.1 : ℤ) : ℝ) := by
    intro i
    have h1 := coeff_principalDivisor_norm f (bcPr L f)
      (Units.map (rationalFunctionsEquivFunctionField (bcL L f)).toMonoidHom (ψ i)) P
    have hψ' : Units.map (rationalFunctionsEquivFunctionField (bcL L f)).symm.toMonoidHom
        (Units.map (rationalFunctionsEquivFunctionField (bcL L f)).toMonoidHom (ψ i)) = ψ i := by
      ext; simp
    rw [hψ', finsum_eq_sum_of_fintype] at h1
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h2
    exact h2
  have hQ : ∀ Q : {Q : Mori.PrimeDivisor (bcL L f) //
      bcPr L f Q.genericPoint = P.genericPoint},
      D'.coeff P - G.coeff Q.1 = ∑ i, r i * (((principalDivisor (ψ i)).coeff Q.1 : ℤ) : ℝ) := by
    intro Q
    have h1 := congrArg (fun E : RDivisor (bcL L f) => E.coeff Q.1) h
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := coeff_restrictAlong_of_eq (bcPr L f) D' Q.1 P Q.2
    rw [DivisorWithCoeffs.coeff_apply] at h2
    rwa [h2] at h1
  have e1 : (d : ℝ) * D'.coeff P - ∑ Q, dg Q * G.coeff Q.1 =
      ∑ i, r i * (((principalDivisor (χ i)).coeff P : ℤ) : ℝ) :=
    mul_sub_sum_eq_sum_mul dg (d : ℝ) (D'.coeff P) (fun Q => G.coeff Q.1) r
      (fun Q i => (((principalDivisor (ψ i)).coeff Q.1 : ℤ) : ℝ))
      (fun i => (((principalDivisor (χ i)).coeff P : ℤ) : ℝ)) hsum hQ hcoefP
  have e2 : B'.coeff P = (d : ℝ)⁻¹ * ∑ Q, dg Q * G.coeff Q.1 := hB'c P
  have e3 : ∑ i, r i / d * (((principalDivisor (χ i)).coeff P : ℤ) : ℝ) =
      (d : ℝ)⁻¹ * ∑ i, r i * (((principalDivisor (χ i)).coeff P : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  change D'.coeff P - B'.coeff P = ∑ i, r i / d * (((principalDivisor (χ i)).coeff P : ℤ) : ℝ)
  rw [e2, e3, ← e1]
  field_simp

end Core

/-- **Descent of an effective representative by norms.** Let `π : X ⟶ U` be dominant,
universally closed and locally of finite type, from an integral scheme to an irreducible one, with
generic fibre `X_η` and Stein field `K'`, let `ι : K' → L` be a finite ring homomorphism into a
field of characteristic zero and `p : X_L = X_η ×_{K'} L ⟶ X_η` the projection. If
`p^♮ D' - G_L = ∑ᵢ rᵢ div(ψᵢ)` with `G_L ≥ 0`, then `D' - B' = ∑ᵢ sᵢ div(χᵢ)` for some `B' ≥ 0`
on `X_η`, real numbers `sᵢ` and rational functions `χᵢ` of `X_η`. -/
@[mmp "lem_bfd_effective_descent"]
public theorem exists_nonneg_sub_eq_sum_of_restrictAlong_geometricGenericFibre
    {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral X] [IrreducibleSpace U] [IsDominant π]
    [UniversallyClosed π] [LocallyOfFiniteType π]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))]
    {L : Type u} [Field L] [CharZero L] (ι : π.steinField →+* L) (hι : ι.Finite)
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)]
    [CompactSpace (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    (D' : RDivisor (π.fiber (genericPoint U))) (G : RDivisor (π.geometricGenericFibre ι))
    (hG : 0 ≤ G) {m : ℕ} (r : Fin m → ℝ)
    (ψ : Fin m → (RationalFunctions (π.geometricGenericFibre ι))ˣ)
    (h : DivisorWithCoeffs.restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) D' -
          G = ∑ i, r i • Divisor.toRDivisor (principalDivisor (ψ i))) :
    ∃ B' : RDivisor (π.fiber (genericPoint U)), 0 ≤ B' ∧
      ∃ (s : Fin m → ℝ) (χ : Fin m → (RationalFunctions (π.fiber (genericPoint U)))ˣ),
        D' - B' = ∑ i, s i • Divisor.toRDivisor (principalDivisor (χ i)) := by
  classical
  haveI : IsIntegral (π.fiber (genericPoint U)) := isIntegral_fiber_genericPoint π
  have hfield : IsField π.steinField := (isField_steinField_and_finite π).1
  haveI : IsIntegral (π.geometricGenericFibre ι) := by
    haveI : ∀ x : π.geometricGenericFibre ι, _root_.IsReduced
        ((π.geometricGenericFibre ι).presheaf.stalk x) := fun x => by
      haveI := IsNormal.stalk_isDomain (X := π.geometricGenericFibre ι) x
      infer_instance
    haveI : AlgebraicGeometry.IsReduced (π.geometricGenericFibre ι) :=
      isReduced_of_isReduced_stalk (π.geometricGenericFibre ι)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) := by
    have h := (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      h.flip ‹_›
  haveI : LocallyOfFiniteType (π.fiber (genericPoint U)).toSpecΓ := by
    have h := Scheme.toSpecΓ_naturality (π.fiberToSpecResidueField (genericPoint U))
    haveI : LocallyOfFiniteType ((π.fiber (genericPoint U)).toSpecΓ ≫
        Spec.map (π.fiberToSpecResidueField (genericPoint U)).appTop) := by
      rw [← h]
      infer_instance
    exact locallyOfFiniteType_of_comp _
      (Spec.map (π.fiberToSpecResidueField (genericPoint U)).appTop)
  letI : Field (π.steinField : Type u) := hfield.toField
  letI : Algebra (π.steinField : Type u) L := ι.toAlgebra
  haveI : CharZero (π.steinField : Type u) := (RingHom.charZero_iff ι.injective).mpr inferInstance
  haveI : Module.Finite (π.steinField : Type u) L := RingHom.finite_algebraMap.mp hι
  exact core (k := (π.steinField : Type u)) (L := L) (π.fiber (genericPoint U)).toSpecΓ D' G hG r ψ h

end MMP.Scheme.Hom
