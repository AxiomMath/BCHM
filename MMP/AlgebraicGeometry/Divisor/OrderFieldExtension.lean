module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth

/-!
# Orders of vanishing along unramified stalk maps and field base change

Let `f : Y ⟶ X` be a dominant morphism of integral, locally Noetherian, normal schemes, `E` a
prime divisor of `Y` and `P` the prime divisor of `X` with generic point `f(ξ_E)`. The stalk map
`𝒪_{X,ξ_P} ⟶ 𝒪_{Y,ξ_E}` is an injective local homomorphism of discrete valuation rings. If its
closed fibre `𝒪_{Y,ξ_E} / 𝔪_{X,ξ_P} 𝒪_{Y,ξ_E}` is reduced, the homomorphism is unramified: it
sends a uniformizer to a uniformizer, so `ord_E (f^* g) = ord_P g` for every rational function
`g` of `X`.

The main source of such morphisms is base change along a field extension `L / k` for which
`K ⊗[k] L` is reduced for every field `K` over `k`, for instance an algebraic extension of a
perfect field. Every stalk map of the projection `Z ×_{Spec k} Spec L ⟶ Z` then has reduced
closed fibre: locally it is `R_p ⟶ (R ⊗[k] L)_q`, whose closed fibre is a localization of the
fibre `κ(p) ⊗[R] (R ⊗[k] L) ≅ κ(p) ⊗[k] L`.

## Main results

* `Algebra.TensorProduct.isReduced_of_isAlgebraic`: `K ⊗[k] L` is reduced for `L` algebraic over
  a perfect field `k` and any field `K` over `k`.
* `IsLocalRing.isReduced_quotient_map_of_ringEquiv`: reducedness of the closed fibre of a
  homomorphism out of a local ring is invariant under isomorphism of the arrow.
* `AlgebraicGeometry.isReduced_quotient_stalkMap_pullback_fst_of_forall`: the stalk maps of
  `Z ×_{Spec k} Spec L ⟶ Z` have reduced closed fibres when every `K ⊗[k] L` is reduced.
* `AlgebraicGeometry.isReduced_quotient_stalkMap_pullback_fst`: the same for `L` algebraic over
  a perfect field `k`.
* `AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_irreducible`: orders along prime
  divisors are preserved when the stalk map sends irreducible elements to irreducible elements.
* `AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isReduced`: orders along prime divisors
  are preserved when the closed fibre of the stalk map is reduced.

## Implementation notes

Flatness of the stalk map is never used: a uniformizer `t` of `𝒪_{X,ξ_P}` maps to `u ϖ^n` for a
uniformizer `ϖ` of `𝒪_{Y,ξ_E}`, and `n ≥ 2` would make the image of `ϖ` a nonzero nilpotent of
the closed fibre `𝒪_{Y,ξ_E} / (t)`. The stalk map of the projection at a point of
`Z ×_{Spec k} Spec L` is identified with `R_p ⟶ (R ⊗[k] L)_q` through the affine chart
`affineBaseChangeLocalModel`.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

/-- For `L` algebraic over a perfect field `k`, `K ⊗[k] L` is reduced for every field `K` over
`k`. -/
theorem Algebra.TensorProduct.isReduced_of_isAlgebraic {k K L : Type*} [Field k]
    [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    _root_.IsReduced (K ⊗[k] L) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have : Algebra.IsIntegral k B := Algebra.IsAlgebraic.isIntegral
  letI : Field B := (isField_of_isIntegral_of_isField' (Field.toIsField k)).toField
  haveI : Algebra.FormallyUnramified k B := Algebra.FormallyUnramified.of_isSeparable k B
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  exact Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] B)

/-- Reducedness of the closed fibre of a homomorphism out of a local ring is invariant under
isomorphism of the arrow. -/
theorem IsLocalRing.isReduced_quotient_map_of_ringEquiv {A A' B B' : Type*} [CommRing A]
    [CommRing A'] [CommRing B] [CommRing B'] [IsLocalRing A] [IsLocalRing A'] (eA : A ≃+* A')
    (eB : B ≃+* B') (φ : A →+* B) (φ' : A' →+* B') (h : ∀ a, eB (φ a) = φ' (eA a))
    (hred : _root_.IsReduced (B' ⧸ (IsLocalRing.maximalIdeal A').map φ')) :
    _root_.IsReduced (B ⧸ (IsLocalRing.maximalIdeal A).map φ) := by
  have hm : (IsLocalRing.maximalIdeal A).map eA.toRingHom = IsLocalRing.maximalIdeal A' :=
    haveI : ((IsLocalRing.maximalIdeal A).map eA).IsMaximal := Ideal.map_isMaximal_of_equiv eA
    IsLocalRing.eq_maximalIdeal this
  have hJ : (IsLocalRing.maximalIdeal A').map φ' =
      ((IsLocalRing.maximalIdeal A).map φ).map eB.toRingHom := by
    rw [← hm, Ideal.map_map, Ideal.map_map]
    congr 1
    ext a
    exact (h a).symm
  exact isReduced_of_injective (Ideal.quotientEquiv _ _ eB hJ).toRingHom
    (Ideal.quotientEquiv _ _ eB hJ).injective

/-- If the fibre of `S` over the prime `p` of `R` is reduced, so is the closed fibre of the local
homomorphism `R_p ⟶ S_q` for every prime `q` of `S` over `p`. -/
private theorem isReduced_quotient_localRingHom {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R S)) (h : _root_.IsReduced (p.Fiber S)) :
    _root_.IsReduced (Localization.AtPrime q ⧸
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) hpq)) := by
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let Sp := Localization M
  let Sq := Localization.AtPrime q
  have hmem : ∀ s : R, s ∈ p.primeCompl → algebraMap R S s ∈ q.primeCompl := fun s hs hq =>
    hs (hpq ▸ hq)
  have hM : ∀ m : M, IsUnit (algebraMap S Sq m) := by
    rintro ⟨_, s, hs, rfl⟩
    exact IsLocalization.map_units Sq ⟨_, hmem s hs⟩
  letI : Algebra Sp Sq :=
    (IsLocalization.lift (M := M) (S := Sp) (g := algebraMap S Sq) hM).toAlgebra
  haveI : IsScalarTower S Sp Sq := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization (Submonoid.map (algebraMap S Sp) q.primeCompl) Sq := by
    refine IsLocalization.isLocalization_of_submonoid_le Sp Sq M q.primeCompl ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  let I : Ideal Sp := (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
    (algebraMap (Localization.AtPrime p) Sp)
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  have hred : _root_.IsReduced (Sp ⧸ I) :=
    isReduced_of_injective (Ideal.Fiber.algEquivQuotient (S := S) p).symm.toRingEquiv.toRingHom
      (Ideal.Fiber.algEquivQuotient (S := S) p).symm.injective
  have hmap : I.map (algebraMap Sp Sq) = (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) hpq) := by
    rw [Ideal.map_map]
    congr 1
    refine IsLocalization.ringHom_ext p.primeCompl ?_
    ext x
    simp [Localization.localRingHom_to_map]
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) Sp x,
      IsScalarTower.algebraMap_apply R S Sp x, ← IsScalarTower.algebraMap_apply S Sp Sq]
    exact (Localization.localRingHom_to_map p q (algebraMap R S) hpq x).symm
  rw [← hmap]
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (Sp ⧸ I)
    (Submonoid.map (algebraMap S Sp) q.primeCompl)) _ hred

/-- If `K ⊗[k] L` is reduced for every field `K` over `k`, then for every `k`-algebra `R` and
prime `q` of `R ⊗[k] L` over the prime `p` of `R`, the closed fibre of `R_p ⟶ (R ⊗[k] L)_q` is
reduced. -/
private theorem isReduced_quotient_localRingHom_includeLeft {k L R : Type u} [Field k] [Field L]
    [Algebra k L] (hL : ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] L))
    [CommRing R] [Algebra k R] (q : PrimeSpectrum (R ⊗[k] L)) :
    _root_.IsReduced (Localization.AtPrime q.asIdeal ⧸
      (IsLocalRing.maximalIdeal (Localization.AtPrime
        (q.comap Algebra.TensorProduct.includeLeftRingHom).asIdeal)).map
        (Localization.localRingHom (q.comap Algebra.TensorProduct.includeLeftRingHom).asIdeal
          q.asIdeal Algebra.TensorProduct.includeLeftRingHom rfl)) := by
  let p := (q.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := L))).asIdeal
  haveI := hL p.ResidueField
  let e : p.ResidueField ⊗[R] (R ⊗[k] L) ≃ₐ[p.ResidueField] p.ResidueField ⊗[k] L :=
    Algebra.TensorProduct.cancelBaseChange k R p.ResidueField p.ResidueField L
  exact isReduced_quotient_localRingHom (S := R ⊗[k] L) p q.asIdeal rfl
    (isReduced_of_injective e.toRingEquiv.toRingHom e.injective)

namespace AlgebraicGeometry

/-- Let `L / k` be a field extension such that `K ⊗[k] L` is reduced for every field `K` over
`k`. Then every stalk map of the projection `Z ×_{Spec k} Spec L ⟶ Z` has reduced closed
fibre. -/
theorem isReduced_quotient_stalkMap_pullback_fst_of_forall {k L : Type u} [Field k] [Field L]
    [Algebra k L] (hL : ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] L))
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    _root_.IsReduced
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).presheaf.stalk y ⧸
        (IsLocalRing.maximalIdeal (Z.presheaf.stalk
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) y))).map
          ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).stalkMap y).hom) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) y)) isOpen_univ
  obtain ⟨-, e, -, -, -, ⟨i⟩⟩ := affineBaseChangeLocalModel k L Z f y U hU hyU
  letI : Algebra k Γ(Z, U) :=
    (CommRingCat.ofHom (Scheme.ΓSpecIso (.of k)).inv.hom ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  let q : PrimeSpectrum (Γ(Z, U) ⊗[k] L) := e.hom ⟨y, hyU⟩
  let eA : Z.presheaf.stalk (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) y) ≃+*
      Localization.AtPrime (q.comap Algebra.TensorProduct.includeLeftRingHom).asIdeal :=
    (Arrow.leftFunc.mapIso i).commRingCatIsoToRingEquiv
  exact IsLocalRing.isReduced_quotient_map_of_ringEquiv eA
    (Arrow.rightFunc.mapIso i).commRingCatIsoToRingEquiv _ _
    (fun a => (congrArg (fun g => g.hom a) i.hom.w).symm)
    (isReduced_quotient_localRingHom_includeLeft hL q)

/-- For `L` algebraic over a perfect field `k`, every stalk map of the projection
`Z ×_{Spec k} Spec L ⟶ Z` has reduced closed fibre. -/
theorem isReduced_quotient_stalkMap_pullback_fst {k L : Type u} [Field k] [PerfectField k]
    [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    _root_.IsReduced
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).presheaf.stalk y ⧸
        (IsLocalRing.maximalIdeal (Z.presheaf.stalk
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) y))).map
          ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).stalkMap y).hom) :=
  isReduced_quotient_stalkMap_pullback_fst_of_forall
    (fun _ _ _ => Algebra.TensorProduct.isReduced_of_isAlgebraic) f y

end AlgebraicGeometry

/-- A homomorphism of discrete valuation rings sending irreducible elements to irreducible
elements preserves the order on fraction fields. -/
private theorem Ring.ordFrac_map_of_irreducible {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') (hφ : ∀ t : R, Irreducible t → Irreducible (φ t)) (e : K →+* K')
    (he : ∀ r, e (algebraMap R K r) = algebraMap R' K' (φ r))
    (x : K) : Ring.ordFrac R' (e x) = Ring.ordFrac R x := by
  have h : ∀ r : R, Ring.ordFrac R' (algebraMap R' K' (φ r)) =
      Ring.ordFrac R (algebraMap R K r) := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    simp only [map_mul, map_pow]
    rw [Ring.ordFrac_of_isUnit (u.isUnit.map φ), Ring.ordFrac_of_isUnit u.isUnit,
      Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible (hφ ϖ hϖ)]
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, he, he, map_div₀, map_div₀, h, h]

/-- An injective local homomorphism of discrete valuation rings with reduced closed fibre sends
irreducible elements to irreducible elements: it is unramified. -/
private theorem IsDiscreteValuationRing.irreducible_map_of_isReduced_quotient {A B : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (φ : A →+* B) [IsLocalHom φ] (hinj : Function.Injective φ)
    (hred : _root_.IsReduced (B ⧸ (IsLocalRing.maximalIdeal A).map φ))
    {t : A} (ht : Irreducible t) : Irreducible (φ t) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hJ : (IsLocalRing.maximalIdeal A).map φ = Ideal.span {φ t} := by
    rw [ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hne : φ t ≠ 0 := fun h => ht.ne_zero (hinj (by rw [h, map_zero]))
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact ht.not_isUnit ((isUnit_map_iff φ t).mp (by simp [hn]))
  obtain rfl | hn1 := eq_or_ne n 1
  · rw [hn, pow_one]
    exact (irreducible_units_mul u).mpr hϖ
  · have h0 : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map φ) ϖ = 0 := by
      refine hred.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton, hn]
      exact Units.mul_left_dvd.mpr dvd_rfl
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton, hn] at h0
    have : ϖ ^ n ∣ ϖ ^ 1 := by
      rw [pow_one]
      exact Units.mul_left_dvd.mp h0
    rw [pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit] at this
    omega

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [AlgebraicGeometry.IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsNormal Y]

/-- Let `f : Y ⟶ X` be a dominant morphism of integral, locally Noetherian, normal schemes, `E` a
prime divisor of `Y` and `P` a prime divisor of `X` with `f(ξ_E) ⤳ ξ_P`. If the stalk map
`𝒪_{X,ξ_P} ⟶ 𝒪_{Y,ξ_E}` sends irreducible elements to irreducible elements, then
`ord_E (f^* g) = ord_P g` for every rational function `g` of `X`. -/
theorem ord_functionFieldMap_of_irreducible (f : Y ⟶ X) [IsDominant f]
    (E : MMP.Mori.PrimeDivisor Y) (P : MMP.Mori.PrimeDivisor X)
    (hsp : f E.genericPoint ⤳ P.genericPoint)
    (hirr : ∀ t : X.presheaf.stalk P.genericPoint, Irreducible t →
      Irreducible ((f.stalkMap E.genericPoint).hom ((X.presheaf.stalkSpecializes hsp).hom t)))
    (g : X.functionField) :
    Y.ord (AlgebraicGeometry.functionFieldMap f g) E.genericPoint = X.ord g P.genericPoint := by
  have := P.isDiscreteValuationRing_localRing
  have := E.isDiscreteValuationRing_localRing
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one E.coheight_genericPoint,
    Scheme.ord_eq_ordHom_of_coheight_eq_one P.coheight_genericPoint]
  congr 2
  exact Ring.ordFrac_map_of_irreducible
    (X.presheaf.stalkSpecializes hsp ≫ f.stalkMap E.genericPoint).hom hirr
    (AlgebraicGeometry.functionFieldMap f)
    (MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes f hsp) g

/-- **Orders along an unramified stalk map.** Let `f : Y ⟶ X` be a dominant morphism of
integral, locally Noetherian, normal schemes, `E` a prime divisor of `Y` and `P` the prime divisor
of `X` with generic point `f(ξ_E)`. If the closed fibre of the stalk map of `f` at `ξ_E` is
reduced, then `ord_E (f^* g) = ord_P g` for every rational function `g` of `X`. -/
theorem ord_functionFieldMap_of_isReduced (f : Y ⟶ X) [IsDominant f]
    (E : MMP.Mori.PrimeDivisor Y) (P : MMP.Mori.PrimeDivisor X)
    (hP : P.genericPoint = f E.genericPoint)
    (hred : _root_.IsReduced (Y.presheaf.stalk E.genericPoint ⧸
      (IsLocalRing.maximalIdeal (X.presheaf.stalk (f E.genericPoint))).map
        (f.stalkMap E.genericPoint).hom))
    (g : X.functionField) :
    Y.ord (AlgebraicGeometry.functionFieldMap f g) E.genericPoint = X.ord g P.genericPoint := by
  have hsp : f E.genericPoint ⤳ P.genericPoint := specializes_of_eq hP.symm
  refine f.ord_functionFieldMap_of_irreducible E P hsp (fun t ht => ?_) g
  have := P.isDiscreteValuationRing_localRing
  have := E.isDiscreteValuationRing_localRing
  have : IsIso (X.presheaf.stalkSpecializes hsp) :=
    MMP.Positivity.isIso_stalkSpecializes_of_eq hP.symm hsp
  let eA := (asIso (X.presheaf.stalkSpecializes hsp)).commRingCatIsoToRingEquiv
  let φ := (f.stalkMap E.genericPoint).hom.comp (X.presheaf.stalkSpecializes hsp).hom
  haveI : IsLocalHom (X.presheaf.stalkSpecializes hsp).hom :=
    ⟨fun a ha => (isUnit_map_iff eA a).mp ha⟩
  have hinj : Function.Injective φ := fun a b hab =>
    IsFractionRing.injective _ X.functionField <| (AlgebraicGeometry.functionFieldMap f).injective
      (by simpa [MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes f hsp, φ] using
        congrArg (algebraMap _ Y.functionField) hab)
  exact IsDiscreteValuationRing.irreducible_map_of_isReduced_quotient φ hinj
    (IsLocalRing.isReduced_quotient_map_of_ringEquiv eA (RingEquiv.refl _) φ _
      (fun _ => rfl) hred) ht

end AlgebraicGeometry.Scheme.Hom
