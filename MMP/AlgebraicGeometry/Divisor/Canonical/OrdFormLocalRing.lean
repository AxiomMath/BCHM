module

public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Orders of top forms under an identification of local rings

Let `X` and `Y` be normal integral locally Noetherian schemes over a field `k`, `P` a prime
divisor of `X` and `Q` a prime divisor of `Y`, and `θ : k(Y) → k(X)` a `k`-linear map of function
fields carrying the local ring `𝒪_{Y,Q} ⊆ k(Y)` onto `𝒪_{X,P} ⊆ k(X)`. Then `θ` is an isomorphism
of fields restricting to an isomorphism `𝒪_{Y,Q} ≅ 𝒪_{X,P}` of discrete valuation rings, so the
order of a rational top form along a prime divisor, which only depends on the local ring inside
the function field, is preserved: `ord_P(θ_* ω) = ord_Q(ω)`.

## Main results

* `MMP.Mori.PrimeDivisor.ordForm_toPluriForms_eq_of_map_range_eq`: if `θ` maps `𝒪_{Y,Q}` onto
  `𝒪_{X,P}`, then `ord_P(θ_* ω) = ord_Q(ω)` for every rational `n`-form `ω` on `Y`.

## Implementation notes

The form `θ_* ω` is the image of `ω` under the map `Ω^n_{k(Y)/k} → Ω^n_{k(X)/k}` induced by `θ`
(`MMP.Mori.topFormsMap`); it is passed as a form `ω` on `X` together with the equation `hω`
identifying it with that image. The order is computed in the `1`-fold tensor power, where it is
the order `MMP.Mori.ordAt` along a local ring, transported along the isomorphism of local rings.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

section FieldLevel

variable {k : Type*} [CommRing k] {d : ℕ}

/-- The `1`-fold tensor power `v^{⊗1}` of a vector. -/
private noncomputable def tprodOne {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (v : L) :
    ZTensorPower K L 1 :=
  PiTensorProduct.tprod K fun _ : Fin 1 => v

/-- The coordinate of `v^{⊗1}` along `b^{⊗1}` is that of `v` along `b`. -/
private theorem ZTensorPower.basis_one_repr_tprodOne {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (b : Module.Basis Unit K L) (v : L) :
    (ZTensorPower.basis b 1).repr (tprodOne v) () = b.repr v () := by
  set c := b.repr v ()
  have hv : v = c • b () := (basis_unit_repr_smul b v).symm
  have h2 : (PiTensorProduct.tprod K (fun _ : Fin 1 => v)) =
      c • PiTensorProduct.tprod K (fun _ : Fin 1 => b ()) := by
    rw [hv]
    simpa using (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin 1 => c) (fun _ => b ())
  change (ZTensorPower.basis b (.ofNat 1)).repr (PiTensorProduct.tprod K (fun _ : Fin 1 => v)) ()
    = c
  rw [h2, ← ZTensorPower.basis_ofNat b 1]
  exact (by simp : ((ZTensorPower.basis b (.ofNat 1)).repr
    (c • (ZTensorPower.basis b (.ofNat 1) ()))) () = c)

variable {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

/-- **Pull-back of a `1`-fold tensor** along a pull-back generator: `u^*(v^{⊗1}) = (u^*v)^{⊗1}`. -/
private theorem pullbackForms_tprodOne {ω₀ : ⋀[K]^d Ω[K⁄k]} (hω : IsPullbackGenerator K' ω₀)
    (v : ⋀[K]^d Ω[K⁄k]) :
    pullbackForms (K' := K') 1 (tprodOne v) = tprodOne (topFormsMap k K K' d v) := by
  rw [pullbackForms_eq hω, pullbackFormsAlong, ZTensorPower.basis_one_repr_tprodOne]
  set b := basisOfSpanSingleton hω.1 hω.ne_zero
  set b' := basisOfSpanSingleton hω.2.1 hω.2.2
  have hv : v = b.repr v () • ω₀ := by
    conv_lhs => rw [← basis_unit_repr_smul b v]
    simp [b]
  have h4 : (PiTensorProduct.tprod K' fun _ : Fin 1 => topFormsMap k K K' d v) =
      algebraMap K K' (b.repr v ()) • PiTensorProduct.tprod K' (fun _ : Fin 1 => b' ()) := by
    conv_lhs => rw [hv, map_smul, ← algebraMap_smul K']
    simpa [b'] using (PiTensorProduct.tprod K').map_smul_univ
      (fun _ : Fin 1 => algebraMap K K' (b.repr v ())) (fun _ => topFormsMap k K K' d ω₀)
  change algebraMap K K' (b.repr v ()) • (ZTensorPower.basis b' (.ofNat 1) () :
    PiTensorProduct K' fun _ : Fin 1 => (⋀[K']^d Ω[K'⁄k])) =
    PiTensorProduct.tprod K' fun _ : Fin 1 => topFormsMap k K K' d v
  rw [ZTensorPower.basis_ofNat b' 1, h4]
  rfl

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A K]
  [IsScalarTower k A K] [IsFractionRing A K] [Algebra A' K'] [IsScalarTower k A' K']
  [IsFractionRing A' K'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A K']
  [IsScalarTower A A' K'] [IsScalarTower A K K'] [IsScalarTower k A K']

/-- The order of the `1`-fold tensor `ω^{⊗1}` of a top form is unchanged by the transport along
bijective maps `A ⟶ A'`, `K ⟶ K'` compatible with the valuations, which sends `ω` to its image in
`Ω^d_{K'/k}`: if `Ω^d_{A/k}` has a generator, its image is a pull-back generator and this is
the invariance of the order under pull-back; otherwise neither side has one and both orders
are `0`. -/
private theorem ordAt_tprodOne_topFormsMap_eq (hbij : Function.Bijective (algebraMap A A'))
    (hbijK : Function.Bijective (algebraMap K K'))
    {v : K → ℤ} {v' : K' → ℤ}
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hunit : ∀ a : A, IsUnit a → v (algebraMap A K a) = 0)
    (hmul' : ∀ x y : K', x ≠ 0 → y ≠ 0 → v' (x * y) = v' x + v' y)
    (hunit' : ∀ a : A', IsUnit a → v' (algebraMap A' K' a) = 0)
    (hvv : ∀ x, v' (algebraMap K K' x) = v x) (ω : ⋀[K]^d Ω[K⁄k]) :
    ordAt A' v' (tprodOne (topFormsMap k K K' d ω) : PluriForms k K' d 1) =
      ordAt A v (tprodOne ω : PluriForms k K d 1) := by
  classical
  by_cases h : ∃ σ : ⋀[A]^d Ω[A⁄k], Submodule.span A {σ} = ⊤ ∧ topFormsMap k A K d σ ≠ 0
  · obtain ⟨σ, hσ, h0⟩ := h
    rw [← pullbackForms_tprodOne
      (.of_bijective hbijK (span_singleton_topFormsMap (nonZeroDivisors A) hσ) h0)]
    exact ordAt_pullbackForms_eq_of_bijective hbij hbijK hmul hunit hmul' hunit' hvv _
  · have h' := mt (exists_generator_iff_of_bijective hbij hbijK).mpr h
    simp only [ordAt, h, h', dite_false]

end FieldLevel

/-- If a ring map of fraction fields `θ : K → K'` maps the image of `A` onto the image of `A'`,
then it is a bijection of fields, restricting to a bijection `ψ : A → A'`. -/
private theorem exists_bijective_of_map_range_eq {A A' K K' : Type*} [CommRing A] [CommRing A']
    [Field K] [Field K'] [Algebra A K] [Algebra A' K'] [IsFractionRing A K]
    [IsFractionRing A' K'] (θ : K →+* K')
    (h : (algebraMap A K).range.map θ = (algebraMap A' K').range) :
    Function.Bijective θ ∧ ∃ ψ : A →+* A', Function.Bijective ψ ∧
      ∀ a, algebraMap A' K' (ψ a) = θ (algebraMap A K a) := by
  have hinj' : Function.Injective (algebraMap A' K') := IsFractionRing.injective A' K'
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  -- every element of the image of `A'` is `θ` of an element of the image of `A`
  have hpre : ∀ x : A', ∃ a : A, θ (algebraMap A K a) = algebraMap A' K' x := fun x => by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (h ▸ ⟨x, rfl⟩ : algebraMap A' K' x ∈ (algebraMap A K).range.map θ)
    exact ⟨a, ha⟩
  have hmem : ∀ a, θ (algebraMap A K a) ∈ (algebraMap A' K').range := fun a => by
    rw [← h]; exact ⟨algebraMap A K a, ⟨a, rfl⟩, rfl⟩
  let e : A' ≃+* (algebraMap A' K').range := RingEquiv.ofBijective (algebraMap A' K').rangeRestrict
    ⟨fun x y hxy => hinj' (congrArg Subtype.val hxy), (algebraMap A' K').rangeRestrict_surjective⟩
  let ψ : A →+* A' :=
    e.symm.toRingHom.comp ((θ.comp (algebraMap A K)).codRestrict (algebraMap A' K').range hmem)
  have hψ : ∀ a, algebraMap A' K' (ψ a) = θ (algebraMap A K a) := fun a =>
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨⟨θ.injective, fun y => ?_⟩, ψ, ⟨fun a b hab => hinj (θ.injective ?_), fun x => ?_⟩, hψ⟩
  · obtain ⟨x, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A') y
    obtain ⟨a, ha⟩ := hpre x
    obtain ⟨b, hb⟩ := hpre s
    exact ⟨algebraMap A K a / algebraMap A K b, by rw [map_div₀, ha, hb]⟩
  · rw [← hψ, ← hψ, hab]
  · obtain ⟨a, ha⟩ := hpre x
    exact ⟨a, hinj' (by rw [hψ, ha])⟩

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

/-- The order of a top form along a prime divisor depends only on the local ring inside the
function field: if `θ : k(Y) → k(X)` is `k`-linear and maps `𝒪_{Y,Q}` onto `𝒪_{X,P}`, then
`ord_P(θ_* ω) = ord_Q(ω)`. -/
theorem PrimeDivisor.ordForm_toPluriForms_eq_of_map_range_eq [IsNormal X] [IsNormal Y]
    (θ : Y.functionField →+* X.functionField)
    (hθk : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sY
      θ.comp (algebraMap k Y.functionField) = algebraMap k X.functionField)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hrange : (algebraMap Q.localRing Y.functionField).range.map θ =
      (algebraMap P.localRing X.functionField).range)
    {n : ℕ} (ω : RationalTopForms sX n) (ωY : RationalTopForms sY n)
    (hω : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sY; letI := θ.toAlgebra
      haveI : IsScalarTower k Y.functionField X.functionField := .of_algebraMap_eq' hθk.symm
      topFormsMap k Y.functionField X.functionField n ωY = ω) :
    P.ordForm (ω.toPluriForms sX) = Q.ordForm (ωY.toPluriForms sY) := by
  classical
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra sY
  let := θ.toAlgebra
  have : IsScalarTower k Y.functionField X.functionField := .of_algebraMap_eq' hθk.symm
  let := stalkAlgebra sX P.genericPoint
  have := isScalarTower_stalk_functionField sX P.genericPoint
  let := stalkAlgebra sY Q.genericPoint
  have := isScalarTower_stalk_functionField sY Q.genericPoint
  have := Q.isDiscreteValuationRing_localRing
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨hθbij, ψ, hψbij, hψ⟩ := exists_bijective_of_map_range_eq
    (A := Q.localRing) (A' := P.localRing) θ hrange
  let := ψ.toAlgebra
  let : Algebra Q.localRing X.functionField :=
    ((algebraMap P.localRing X.functionField).comp ψ).toAlgebra
  have : IsScalarTower Q.localRing P.localRing X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q.localRing Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq hψ
  have hkψ : ∀ c : k, ψ (algebraMap k Q.localRing c) = algebraMap k P.localRing c := fun c => by
    apply IsFractionRing.injective P.localRing X.functionField
    rw [hψ, ← IsScalarTower.algebraMap_apply k Q.localRing Y.functionField,
      ← IsScalarTower.algebraMap_apply k P.localRing X.functionField]
    exact RingHom.congr_fun hθk c
  have : IsScalarTower k Q.localRing P.localRing :=
    IsScalarTower.of_algebraMap_eq fun c => (hkψ c).symm
  have : IsScalarTower k Q.localRing X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change _ = algebraMap P.localRing X.functionField (ψ (algebraMap k Q.localRing c))
      rw [hkψ, ← IsScalarTower.algebraMap_apply]
  have hvv : ∀ x : Y.functionField, X.ord (algebraMap Y.functionField X.functionField x)
      P.genericPoint = Y.ord x Q.genericPoint := fun x => by
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one P.coheight_genericPoint,
      Scheme.ord_eq_ordHom_of_coheight_eq_one Q.coheight_genericPoint]
    congr 2
    exact MMP.Positivity.ordFrac_map_of_ringEquiv (RingEquiv.ofBijective ψ hψbij) θ
      (fun r => (hψ r).symm) x
  rw [← hω]
  exact ordAt_tprodOne_topFormsMap_eq hψbij hθbij Q.ord_mul_of_ne_zero
    (fun _ ha => Q.ord_algebraMap_of_isUnit ha) P.ord_mul_of_ne_zero
    (fun _ ha => P.ord_algebraMap_of_isUnit ha) hvv _

end MMP.Mori
