module

public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
import MMP.AlgebraicGeometry.Singularities.DivisorOfFunctionFieldTransport
import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreExistsProperAux

/-!
# Identifications of function fields

Let `X` and `Y` be integral schemes. A ring map `θ : k(Y) → k(X)` is determined by the point
`Spec k(X) ⟶ Spec k(Y) ⟶ Y` it induces, and a pair of dominant morphisms `p : A ⟶ X`,
`q : A ⟶ Y` inducing isomorphisms of function fields identifies `k(Y)` with `k(X)`: the
identification is `(p^*)⁻¹ ∘ q^*`. When `X` and `Y` are schemes over a field `k` and `θ` is
compatible with the structure morphisms, `θ` transports divisors of the function field `k(X)` to
divisors of `k(Y)`.

We also record two facts on divisors over a normal variety `X`: for a divisor `(Y, f, E)` over
`X` with `f` proper, `f(η_E)` is the generic point of the centre `f(E)`, and over a perfect field
the log discrepancy `a_ℓ(F, X, D)` of a divisor `F` of `k(X)` does not depend on the canonical
divisor, nor on the index, it is computed with.

## Main results

* `AlgebraicGeometry.exists_bijective_ringHom_of_specMap_eq`: a point `Spec k(X) ⟶ Y` which is
  `q` along a pair `p : A ⟶ X`, `q : A ⟶ Y` of birational dominant morphisms is induced by a ring
  isomorphism `k(Y) ≅ k(X)`.
* `AlgebraicGeometry.Scheme.specMap_comp_fromSpecStalk_inj`: a ring map out of a stalk `𝒪_{X,x}`
  is determined by the point of `X` it induces.
* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_id`: the identity rational map induces
  the generic point.
* `MMP.Flips.IsDivisorOfFunctionField.comap_of_bijective`: transport of divisors of the function
  field along an isomorphism of function fields over `k`.
* `MMP.Flips.ProperDivisorOver.isGenericPoint_center`: `f(η_E)` is the generic point of the
  centre of `(Y, f, E)`.
* `MMP.Flips.IsLogDiscrepancy.eq`: the log discrepancy is unique.
-/

public section

universe u

open CategoryTheory
open scoped WithZero

namespace AlgebraicGeometry

/-- Let `p : A ⟶ X` and `q : A ⟶ Y` be dominant morphisms of integral schemes inducing
isomorphisms of function fields. A point `m : Spec k(X) ⟶ Y` which is `q` along `p` is induced by
the ring isomorphism `θ = (p^*)⁻¹ ∘ q^* : k(Y) → k(X)`. -/
theorem exists_bijective_ringHom_of_specMap_eq {X Y A : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsIntegral A] (m : Spec X.functionField ⟶ Y) (p : A ⟶ X) (q : A ⟶ Y)
    [IsDominant p] [IsDominant q] (hp : Function.Bijective (functionFieldMap p))
    (hq : Function.Bijective (functionFieldMap q))
    (hA : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ m =
      A.fromSpecStalk (genericPoint A) ≫ q) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = m := by
  let ep := RingEquiv.ofBijective (functionFieldMap p) hp
  have hθ : (functionFieldMap p).comp (ep.symm.toRingHom.comp (functionFieldMap q)) =
      functionFieldMap q :=
    RingHom.ext fun s => ep.apply_symm_apply _
  have : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hp
  refine ⟨ep.symm.toRingHom.comp (functionFieldMap q), ep.symm.bijective.comp hq, ?_⟩
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))), hA, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ]
  exact functionFieldMap_fromSpecStalk q

/-- A ring map out of the stalk `𝒪_{X,x}` is determined by the point of `X` it induces. -/
theorem Scheme.specMap_comp_fromSpecStalk_inj {X : Scheme.{u}} {x : X} {R : Type u}
    [CommRing R] {θ₁ θ₂ : X.presheaf.stalk x →+* R} :
    Spec.map (CommRingCat.ofHom θ₁) ≫ X.fromSpecStalk x =
      Spec.map (CommRingCat.ofHom θ₂) ≫ X.fromSpecStalk x ↔ θ₁ = θ₂ :=
  ⟨fun h => congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp h)),
    fun h => h ▸ rfl⟩

/-- The point `Spec k(X) ⟶ X` of the identity rational map is the generic point. -/
@[simp]
theorem Scheme.RationalMap.fromFunctionField_id {X : Scheme.{u}} [IrreducibleSpace X] :
    (Scheme.RationalMap.id X).fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  rw [Scheme.RationalMap.id, Scheme.RationalMap.fromFunctionField_toRationalMap]
  simp [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.id]

end AlgebraicGeometry

namespace MMP.Flips

open AlgebraicGeometry

variable {k : Type u} [Field k]

/-- A ring map `θ : k(Y) → k(X)` compatible with the structure morphisms to `Spec k` is
`k`-linear. -/
private theorem map_algebraMap_of_specMap_comp_eq {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y]
    {θ : Y.functionField →+* X.functionField}
    (hover : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) ≫ sY =
      X.fromSpecStalk (genericPoint X) ≫ sX) (c : k) :
    letI := Mori.functionFieldAlgebra sX
    letI := Mori.functionFieldAlgebra sY
    θ (algebraMap k Y.functionField c) = algebraMap k X.functionField c := by
  letI := Mori.functionFieldAlgebra sX
  letI := Mori.functionFieldAlgebra sY
  rw [Helpers_lem_bcv_scaling_centre_projective.fromSpecStalk_genericPoint_comp sY,
    Helpers_lem_bcv_scaling_centre_projective.fromSpecStalk_genericPoint_comp sX,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hover
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hover)) c

/-- A divisor `v` of the function field `k(X)`, transported along a ring isomorphism
`θ : k(Y) ≅ k(X)` compatible with the structure morphisms to `Spec k`, is a divisor of `k(Y)`. -/
theorem IsDivisorOfFunctionField.comap_of_bijective {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y] {v : Valuation X.functionField ℤᵐ⁰}
    (hv : IsDivisorOfFunctionField k sX v) {θ : Y.functionField →+* X.functionField}
    (hθ : Function.Bijective θ)
    (hover : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) ≫ sY =
      X.fromSpecStalk (genericPoint X) ≫ sX) :
    IsDivisorOfFunctionField k sY (v.comap θ) :=
  hv.comap_ringEquiv (RingEquiv.ofBijective θ hθ).symm fun c =>
    (RingEquiv.symm_apply_eq _).mpr (map_algebraMap_of_specMap_comp_eq hover c).symm

/-- For a divisor `(Y, f, E)` over `X` with `f` proper, the image `f(η_E)` of the generic point
of `E` is the generic point of the centre `f(E)`. -/
theorem ProperDivisorOver.isGenericPoint_center {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (E : ProperDivisorOver k sX) : IsGenericPoint (E.f E.E.genericPoint) (E.center : Set X) := by
  rw [coe_center, ← E.isClosed_image_support.closure_eq]
  exact E.toDivisorOver.isGenericPoint_center

/-- **The log discrepancy is unique.** Over a perfect field, the log discrepancy `a_ℓ(F, X, D)`
of a divisor `F` of `k(X)` does not depend on the canonical divisor, nor on the index, it is
computed with: compute both with the same canonical divisor by
`MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor`, and compare by `MMP.Flips.IsDiscrepancy.eq`. -/
theorem IsLogDiscrepancy.eq [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n n' : ℕ} {K K' : Mori.Divisor X} {D : Mori.RDivisor X} {F : Valuation X.functionField ℤᵐ⁰}
    {b b' : ℝ} (h : IsLogDiscrepancy sX n K D F b) (h' : IsLogDiscrepancy sX n' K' D F b') :
    b = b' := by
  obtain ⟨a', ha', rfl⟩ := h'
  obtain ⟨a, ha, rfl⟩ := IsLogDiscrepancy.of_isCanonicalDivisor ha'.1 ha'.2.1 h
  rw [ha.eq ha']

end MMP.Flips
