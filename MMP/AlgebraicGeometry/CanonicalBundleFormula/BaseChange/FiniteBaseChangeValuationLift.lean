module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteSurjectivePrimeImage
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Morphisms.FiniteFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationVariety
import all MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
import all MMP.AlgebraicGeometry.FunctionField.DivisorialValuationModel

/-!
# Lifting divisors along a finite base change

Let `k` be a field of characteristic zero, `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` proper surjective
morphisms of normal `k`-varieties, `τ : Y₂ ⟶ Y₁` a finite surjective morphism and `ν : X₂ ⟶ X₁` a
proper, generically finite, surjective morphism with `f₁ ν = τ f₂`, and assume that `f₁` is a
contraction or `τ` is an isomorphism. Let `P₂` be a prime divisor of `Y₂` and `(Z, g, E)` a divisor
over `X₁` whose centre lies over the generic point of `P₁ = τ(P₂)`, that is,
`f₁(g(η_E)) = τ(η_{P₂})`, where `η` denotes a generic point. Then there is a divisor `(Z', g', E')`
over `X₂` with `ord_{E'}|_{k(X₁)} = e · ord_E` for some integer `e ≥ 1` and
`f₂(g'(η_{E'})) = η_{P₂}`.

## Main results

* `Flips.ProperDivisorOver.exists_lift_of_finiteBaseChange`: a divisor `(Z, g, E)` over `X₁` with
  `f₁(g(η_E)) = τ(η_{P₂})` lifts to a divisor `(Z', g', E')` over `X₂` with
  `ord_{E'}|_{k(X₁)} = e · ord_E` for some `e ≥ 1` and `f₂(g'(η_{E'})) = η_{P₂}`.

## Implementation notes

* `X₁` and `Y₁` are `k`-varieties with structure morphisms `s_{X₁}` and `s_{Y₁}` to `Spec k`;
  `X₂` and `Y₂` are `k`-schemes through `ν ≫ s_{X₁}` and `τ ≫ s_{Y₁}`, and `f₁` is a `k`-morphism
  (`f₁ ≫ s_{Y₁} = s_{X₁}`).
* *Generically finite* is the finiteness of `k(X₂)` over `k(X₁)`.
* A divisor `(Z, g, E)` over `X₁` is a `Flips.ProperDivisorOver`: a prime divisor `E` of a normal
  variety `Z` with a proper birational morphism `g : Z ⟶ X₁`. [Ambro2004] requires `g` projective
  and `Z` smooth, a special case of `Flips.ProperDivisorOver`.
* The point `η_{P₁}` is written `τ(η_{P₂})`: for finite surjective `τ`, `τ(P₂)` is a prime
  divisor of `Y₁` with generic point `τ(η_{P₂})`.
* `ord_{E'}|_{k(X₁)} = e · ord_E` reads `ord_{E'}(ν^* h) = ord_E(h)^e` in the multiplicative
  value group `ℤᵐ⁰`.
* [Ambro2004] works over `ℂ`, whereas `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

open scoped WithZero

section Helpers

open TensorProduct IsDedekindDomain

/-- There is a prime of `A ⊗[S] O` containing the maximal ideal of `A` and a maximal ideal `m` of
`O` lying over the maximal ideal of `S`. -/
private theorem exists_prime_tensor {S A O : Type u} [CommRing S] [CommRing A] [CommRing O]
    [IsLocalRing S] [IsLocalRing A]
    [Algebra S A] [Algebra S O] [IsLocalHom (algebraMap S A)] [Algebra.IsIntegral S O]
    (m : Ideal O) [m.IsMaximal]
    (hm : m.comap (algebraMap S O) = IsLocalRing.maximalIdeal S) :
    ∃ P : Ideal (A ⊗[S] O), P.IsPrime ∧
      (∀ a ∈ IsLocalRing.maximalIdeal A, (a ⊗ₜ[S] (1 : O)) ∈ P) ∧
      (∀ o ∈ m, ((1 : A) ⊗ₜ[S] o) ∈ P) := by
  classical
  let κS := IsLocalRing.ResidueField S
  let κA := IsLocalRing.ResidueField A
  let Ω := AlgebraicClosure κA
  letI : Algebra κS κA := (IsLocalRing.ResidueField.map (algebraMap S A)).toAlgebra
  letI : Algebra κS Ω := ((algebraMap κA Ω).comp (algebraMap κS κA)).toAlgebra
  letI : Algebra S Ω := ((algebraMap κS Ω).comp (IsLocalRing.residue S)).toAlgebra
  have hker : ∀ s ∈ IsLocalRing.maximalIdeal S, Ideal.Quotient.mk m (algebraMap S O s) = 0 := by
    intro s hs
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hm]
    exact hs
  let φ : κS →+* O ⧸ m := Ideal.Quotient.lift (IsLocalRing.maximalIdeal S)
    ((Ideal.Quotient.mk m).comp (algebraMap S O)) hker
  letI : Algebra κS (O ⧸ m) := φ.toAlgebra
  have hφ : ∀ s : S, algebraMap κS (O ⧸ m) (IsLocalRing.residue S s) =
      Ideal.Quotient.mk m (algebraMap S O s) := fun s => rfl
  haveI : IsScalarTower S κS (O ⧸ m) :=
    IsScalarTower.of_algebraMap_eq (fun s => (hφ s).symm)
  haveI : Algebra.IsAlgebraic κS (O ⧸ m) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : IsIntegral S (Ideal.Quotient.mk m o) :=
      (Algebra.IsIntegral.isIntegral (R := S) o).map (Ideal.Quotient.mkₐ S m)
    exact (h1.tower_top (A := κS)).isAlgebraic
  let ψO : (O ⧸ m) →ₐ[κS] Ω := IsAlgClosed.lift
  let f : A →ₐ[S] Ω :=
    { (algebraMap κA Ω).comp (IsLocalRing.residue A) with
      commutes' := fun s => by
        change algebraMap κA Ω (IsLocalRing.residue A (algebraMap S A s)) =
          algebraMap κS Ω (IsLocalRing.residue S s)
        rfl }
  let g : O →ₐ[S] Ω :=
    { (ψO : (O ⧸ m) →+* Ω).comp (Ideal.Quotient.mk m) with
      commutes' := fun s => by
        change ψO (Ideal.Quotient.mk m (algebraMap S O s)) = algebraMap κS Ω (IsLocalRing.residue S s)
        rw [← hφ]
        exact ψO.commutes _ }
  let ψ : A ⊗[S] O →ₐ[S] Ω := Algebra.TensorProduct.productMap f g
  refine ⟨RingHom.ker ψ, RingHom.ker_isPrime _, fun a ha => ?_, fun o ho => ?_⟩
  · rw [RingHom.mem_ker]
    change f a * g 1 = 0
    have : f a = 0 := by
      change algebraMap κA Ω (IsLocalRing.residue A a) = 0
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr ha, map_zero]
    rw [this, zero_mul]
  · rw [RingHom.mem_ker]
    change f 1 * g o = 0
    have : g o = 0 := by
      change ψO (Ideal.Quotient.mk m o) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ho, map_zero]
    rw [this, mul_zero]

/-- If an `S`-basis of `O` stays linearly independent over `A` in `K`, then `A ⊗[S] O → K` is
injective. -/
private theorem tensor_productMap_injective {S A O K : Type u} [CommRing S] [CommRing A]
    [CommRing O] [Field K] [Algebra S A] [Algebra S O] [Algebra S K] [Algebra A K]
    [IsScalarTower S A K]
    (f₂ : O →ₐ[S] K) {ι : Type*} [Fintype ι] (b : Module.Basis ι S O)
    (hb : LinearIndependent A (fun i => f₂ (b i))) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom S A K) f₂) := by
  classical
  set Φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom S A K) f₂ with hΦ
  let B := Algebra.TensorProduct.basis A b
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsum := B.sum_repr x
  have key : ∀ (c : A) (y : A ⊗[S] O), Φ (c • y) = algebraMap A K c * Φ y := by
    intro c y
    rw [Algebra.smul_def, map_mul]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp [hΦ]
  have hB : ∀ i, Φ (B i) = f₂ (b i) := by
    intro i
    simp [B, Algebra.TensorProduct.basis_apply, hΦ]
  have h0 : ∑ i, B.repr x i • f₂ (b i) = 0 := by
    have : Φ x = ∑ i, algebraMap A K (B.repr x i) * Φ (B i) := by
      conv_lhs => rw [← hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => key _ _
    rw [hx] at this
    simp only [Algebra.smul_def]
    rw [this]
    simp [hB]
  have h1 := Fintype.linearIndependent_iff.mp hb _ h0
  rw [← B.sum_repr x]
  simp [h1]

/-- Linear disjointness: a `k₁`-basis of `L` stays linearly independent over `F` in `K`, when
`F ⊗[k₁] L → K` is injective. -/
private theorem linearIndependent_of_injective_productMap {k₁ F L K : Type u} [Field k₁]
    [Field F] [Field L] [Field K] [Algebra k₁ F] [Algebra k₁ L] [Algebra F K] [Algebra L K]
    [Algebra k₁ K] [IsScalarTower k₁ F K] [IsScalarTower k₁ L K]
    (hdisj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K)))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k₁ L) :
    LinearIndependent F (fun i => algebraMap L K (b i)) := by
  classical
  set Θ := Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K) with hΘ
  let B := Algebra.TensorProduct.basis F b
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : Θ (∑ i, g i • B i) = 0 := by
    rw [map_sum]
    have : ∀ i, Θ (g i • B i) = g i • algebraMap L K (b i) := by
      intro i
      rw [Algebra.smul_def, map_mul]
      simp [B, Algebra.TensorProduct.basis_apply, hΘ, Algebra.smul_def]
    simp only [this]
    exact hg
  have h2 : ∑ i, g i • B i = 0 := hdisj (by rw [h1, map_zero])
  exact Fintype.linearIndependent_iff.mp B.linearIndependent g h2

/-- An element of the valuation ring of a height one prime of a Dedekind domain is a fraction
with denominator outside the prime. -/
private theorem exists_frac_of_valuation_le_one {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (x : K)
    (hx : v.valuation K x ≤ 1) :
    ∃ t s : R, s ∉ v.asIdeal ∧ x * algebraMap R K s = algebraMap R K t := by
  have hmem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
    exact hx
  obtain ⟨⟨t, s⟩, h⟩ := IsLocalization.surj (v.asIdeal.primeCompl)
    (⟨x, hmem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
  refine ⟨t, s, s.2, ?_⟩
  have := congrArg Subtype.val h
  exact this

/-- A valuation which is `≤ 1` on a Dedekind domain `R` and `< 1` exactly on the height one
prime `v` has the same valuation ring as `v`. -/
private theorem valuation_le_one_iff_of_dominates {R K Γ : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [LinearOrderedCommGroupWithZero Γ]
    (v : HeightOneSpectrum R) (u : Valuation K Γ)
    (h1 : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (h2 : ∀ r : R, r ∈ v.asIdeal ↔ u (algebraMap R K r) < 1) (y : K) :
    u y ≤ 1 ↔ v.valuation K y ≤ 1 := by
  have h3 : ∀ s : R, s ∉ v.asIdeal → u (algebraMap R K s) = 1 := fun s hs =>
    le_antisymm (h1 s) (not_lt.mp fun h => hs ((h2 s).mpr h))
  constructor
  · intro hy
    by_contra hv
    have hy0 : y ≠ 0 := by rintro rfl; exact hv (by simp)
    have hvinv : v.valuation K y⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp hv)
    obtain ⟨t, s, hs, hts⟩ := exists_frac_of_valuation_le_one v y⁻¹ hvinv.le
    have hvs : v.valuation K (algebraMap R K s) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hs
    have ht : t ∈ v.asIdeal := by
      rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
      have := congrArg (v.valuation K) hts
      rw [map_mul, hvs, mul_one] at this
      rw [← this]
      exact hvinv
    have hut : u (algebraMap R K t) < 1 := (h2 t).mp ht
    have hus := h3 s hs
    have := congrArg u hts
    rw [map_mul, hus, mul_one] at this
    have hlt : u y⁻¹ < 1 := this ▸ hut
    rw [map_inv₀] at hlt
    have hu0 : 0 < u y := zero_lt_iff.mpr (by simpa using hy0)
    exact absurd hlt (not_lt.mpr ((one_le_inv₀ hu0).mpr hy))
  · intro hy
    obtain ⟨t, s, hs, hts⟩ := exists_frac_of_valuation_le_one v y hy
    have := congrArg u hts
    rw [map_mul, h3 s hs, mul_one] at this
    rw [this]
    exact h1 t

/-- Elements integral over a ring mapping into the valuation ring have valuation `≤ 1`. -/
private theorem val_le_one_of_isIntegral {S L Γ : Type*} [CommRing S] [Field L] [Algebra S L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    (hS : ∀ s : S, v (algebraMap S L s) ≤ 1) {x : L} (hx : IsIntegral S x) : v x ≤ 1 := by
  letI : Algebra S v.integer := ((algebraMap S L).codRestrict v.integer
    (fun s => (v.mem_integer_iff _).mpr (hS s))).toAlgebra
  haveI : IsScalarTower S v.integer L := IsScalarTower.of_algebraMap_eq (fun s => rfl)
  exact (Valuation.Integers.isIntegral_iff_v_le_one (O := v.integer)
    (Valuation.integer.integers v)).mp (hx.tower_top)

/-- If a maximal ideal `v` of a Dedekind domain `Ō` over `K` lies over the height one prime `vR` of
`R` through `ι : R → Ō`, compatibly with `R → F → K`, then `v` restricted to `F` has the valuation
ring of `vR`. -/
private theorem valuation_comap_le_one_iff {R F K Ō : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field K] [Algebra F K] [CommRing Ō]
    [IsDedekindDomain Ō] [Algebra Ō K] [IsFractionRing Ō K]
    (vR : HeightOneSpectrum R) (v : HeightOneSpectrum Ō) (ι : R →+* Ō)
    (hι : ∀ r, algebraMap F K (algebraMap R F r) = algebraMap Ō K (ι r))
    (hQ : ∀ r, ι r ∈ v.asIdeal ↔ r ∈ vR.asIdeal) (x : F) :
    v.valuation K (algebraMap F K x) ≤ 1 ↔ vR.valuation F x ≤ 1 :=
  valuation_le_one_iff_of_dominates (K := F) vR ((v.valuation K).comap (algebraMap F K))
    (fun r => by
      change v.valuation K (algebraMap F K (algebraMap R F r)) ≤ 1
      rw [hι]
      exact HeightOneSpectrum.valuation_le_one v (ι r))
    (fun r => by
      change r ∈ vR.asIdeal ↔ v.valuation K (algebraMap F K (algebraMap R F r)) < 1
      rw [hι]
      exact (hQ r).symm.trans (HeightOneSpectrum.valuation_lt_one_iff_mem v (ι r)).symm) x

/-- A valuation of `L` which is `≤ 1` on a local ring `S` and `< 1` on its maximal ideal is `< 1`
on a maximal ideal of the integral closure of `S` in `L` lying over the maximal ideal of `S`. -/
private theorem exists_maximalIdeal_integralClosure {S L : Type*} [CommRing S] [IsLocalRing S]
    [Field L] [Algebra S L] (vR : Valuation L (WithZero (Multiplicative ℤ)))
    (hR1 : ∀ s : S, vR (algebraMap S L s) ≤ 1)
    (hR2 : ∀ s ∈ IsLocalRing.maximalIdeal S, vR (algebraMap S L s) < 1) :
    ∃ m : Ideal (integralClosure S L), m.IsMaximal ∧
      (∀ o : integralClosure S L, o ∈ m ↔ vR (algebraMap (integralClosure S L) L o) < 1) ∧
      m.comap (algebraMap S (integralClosure S L)) = IsLocalRing.maximalIdeal S := by
  set O := integralClosure S L
  have hOle : ∀ o : O, vR (algebraMap O L o) ≤ 1 := fun o =>
    val_le_one_of_isIntegral vR hR1 o.2
  let m : Ideal O :=
    { carrier := {o | vR (algebraMap O L o) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact lt_of_le_of_lt (vR.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc vR (algebraMap O L c) * vR (algebraMap O L x) ≤ 1 * vR (algebraMap O L x) :=
              mul_le_mul' (hOle c) le_rfl
          _ < 1 := by rw [one_mul]; exact hx }
  have hm_mem : ∀ o : O, o ∈ m ↔ vR (algebraMap O L o) < 1 := fun o => Iff.rfl
  haveI hmprime : m.IsPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have : (1 : O) ∈ m := h ▸ Submodule.mem_top
      rw [hm_mem, map_one, map_one] at this
      exact lt_irrefl _ this
    · rw [hm_mem, map_mul, map_mul] at hab
      by_contra hcon
      have hcon' := not_or.mp hcon
      rw [hm_mem, hm_mem] at hcon'
      have h1 := le_antisymm (hOle a) (not_lt.mp hcon'.1)
      have h2 := le_antisymm (hOle b) (not_lt.mp hcon'.2)
      rw [h1, h2, mul_one] at hab
      exact lt_irrefl _ hab
  have hmS : m.comap (algebraMap S O) = IsLocalRing.maximalIdeal S := by
    ext s
    rw [Ideal.mem_comap, hm_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have : algebraMap O L (algebraMap S O s) = algebraMap S L s :=
      (IsScalarTower.algebraMap_apply S O L s).symm
    rw [this]
    refine ⟨fun h hu => ?_, fun h => hR2 s ((IsLocalRing.mem_maximalIdeal s).mpr h)⟩
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    have h1 : vR (algebraMap S L s) * vR (algebraMap S L t) = 1 := by
      rw [← map_mul, ← map_mul, ht]; simp
    exact (h1.symm.le.trans (mul_le_of_le_one_right' (hR1 t))).not_gt h
  exact ⟨m, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap S O)
    Algebra.IsIntegral.isIntegral m (by rw [hmS]; infer_instance), hm_mem, hmS⟩

/-- **Extension of a discrete valuation to a finite extension, dominating a second one.** Let `S`
be a discrete valuation ring with fraction field `k₁`, `A` a discrete valuation ring with
fraction field `F` dominating `S`, `L / k₁` and `K / F` finite extensions with `F ⊗[k₁] L → K`
injective, and `vR` a valuation of `L` dominating `S`. Then there is a maximal ideal of the
integral closure of `A` in `K` whose valuation extends the valuation of `A` and has the valuation
ring of `vR` as its restriction to `L`. -/
private theorem exists_dvr_ext
    {k₁ F L K S A : Type u} [Field k₁] [Field F] [Field L] [Field K]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra S k₁] [IsFractionRing S k₁] [Algebra A F] [IsFractionRing A F]
    [Algebra k₁ F] [Algebra k₁ L] [Algebra F K] [Algebra L K] [Algebra k₁ K]
    [IsScalarTower k₁ F K] [IsScalarTower k₁ L K]
    [Algebra S F] [IsScalarTower S k₁ F] [Algebra S L] [IsScalarTower S k₁ L]
    [Algebra S K] [IsScalarTower S L K] [IsScalarTower S F K]
    [Algebra S A] [IsLocalHom (algebraMap S A)] [IsScalarTower S A F]
    [Algebra A K] [IsScalarTower A F K] [IsScalarTower S A K]
    [CharZero k₁] [CharZero F]
    [Module.Finite F K] [Module.Finite k₁ L]
    [IsDedekindDomain (integralClosure A K)] [IsFractionRing (integralClosure A K) K]
    (vR : Valuation L (WithZero (Multiplicative ℤ)))
    (hR1 : ∀ s : S, vR (algebraMap S L s) ≤ 1)
    (hR2 : ∀ s ∈ IsLocalRing.maximalIdeal S, vR (algebraMap S L s) < 1)
    (hdisj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K))) :
    ∃ v : HeightOneSpectrum (integralClosure A K),
      Module.Finite A (integralClosure A K) ∧
      (∀ x : F, v.valuation K (algebraMap F K x) ≤ 1 ↔ ∃ a : A, algebraMap A F a = x) ∧
      (∀ y : L, v.valuation K (algebraMap L K y) ≤ 1 ↔ vR y ≤ 1) := by
  classical
  haveI : PerfectField k₁ := PerfectField.ofCharZero
  haveI : PerfectField F := PerfectField.ofCharZero
  set O := integralClosure S L with hO
  haveI : IsDedekindDomain O := IsIntegralClosure.isDedekindDomain S k₁ L O
  haveI : Module.Finite S O := IsIntegralClosure.finite S k₁ L O
  haveI : IsFractionRing O L := IsIntegralClosure.isFractionRing_of_finite_extension S k₁ L O
  have hOle : ∀ o : O, vR (algebraMap O L o) ≤ 1 := fun o =>
    val_le_one_of_isIntegral vR hR1 o.2
  obtain ⟨m, hmmax, hm_mem, hmS⟩ : ∃ m : Ideal O, m.IsMaximal ∧
      (∀ o : O, o ∈ m ↔ vR (algebraMap O L o) < 1) ∧
      m.comap (algebraMap S O) = IsLocalRing.maximalIdeal S :=
    exists_maximalIdeal_integralClosure vR hR1 hR2
  haveI hmprime : m.IsPrime := hmmax.isPrime

  obtain ⟨P, hPprime, hPA, hPO⟩ := exists_prime_tensor (S := S) (A := A) (O := O) m hmS
  haveI : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective S L).mpr (by
    rw [IsScalarTower.algebraMap_eq S k₁ L]
    exact (algebraMap k₁ L).injective.comp (IsFractionRing.injective S k₁))
  haveI : Module.Free S O := Module.free_of_finite_type_torsion_free'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid O (nonZeroDivisors S)) L :=
    IsIntegralClosure.isLocalization S k₁ L O
  let b := Module.Free.chooseBasis S O
  let bL : Module.Basis _ k₁ L := b.localizationLocalization k₁ (nonZeroDivisors S) L
  have hbL : ∀ i, bL i = algebraMap O L (b i) := fun i => by simp [bL]
  have hli : LinearIndependent F (fun i => algebraMap L K (bL i)) :=
    linearIndependent_of_injective_productMap hdisj bL
  have hliA : LinearIndependent A (fun i => algebraMap L K (bL i)) := hli.restrict_scalars' A
  let f₂ : O →ₐ[S] K := (IsScalarTower.toAlgHom S L K).comp (IsScalarTower.toAlgHom S O L)
  have hf₂ : ∀ o, f₂ o = algebraMap L K (algebraMap O L o) := fun o => rfl
  have hinj := tensor_productMap_injective (A := A) f₂ b (by simpa [hbL, hf₂] using hliA)
  set Φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom S A K) f₂ with hΦ
  have hΦtmul : ∀ (a : A) (o : O), Φ (a ⊗ₜ[S] o) = algebraMap A K a * f₂ o := fun a o => by
    simp [hΦ]
  have hΦint : ∀ x : A ⊗[S] O, IsIntegral A (Φ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact isIntegral_zero
    | tmul a o =>
      rw [hΦtmul]
      refine isIntegral_algebraMap.mul ?_
      exact ((Algebra.IsIntegral.isIntegral (R := S) o).map f₂).tower_top (A := A)
    | add x y hx hy => rw [map_add]; exact hx.add hy
  let Φ' : A ⊗[S] O →+* integralClosure A K :=
    Φ.toRingHom.codRestrict (integralClosure A K).toSubring hΦint
  have hΦ'val : ∀ x, (Φ' x : K) = Φ x := fun x => rfl
  have hΦ'inj : Function.Injective Φ' := fun x y h => hinj (congrArg Subtype.val h)
  letI : Algebra (A ⊗[S] O) (integralClosure A K) := Φ'.toAlgebra
  haveI : IsScalarTower A (A ⊗[S] O) (integralClosure A K) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      apply Subtype.ext
      show algebraMap A K a = Φ (algebraMap A (A ⊗[S] O) a)
      rw [Algebra.TensorProduct.algebraMap_apply, hΦtmul]
      simp)
  haveI : Algebra.IsIntegral (A ⊗[S] O) (integralClosure A K) := Algebra.IsIntegral.tower_top A
  haveI := hPprime
  obtain ⟨Q, -, hQprime, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (R := A ⊗[S] O) (S := integralClosure A K) P ⊥ (by
      intro x hx
      have hx' : Φ' x = 0 := hx
      have : x = 0 := hΦ'inj (by rw [hx', map_zero])
      rw [this]
      exact P.zero_mem)
  have hQP' : ∀ x : A ⊗[S] O, Φ' x ∈ Q ↔ x ∈ P := fun x => by
    rw [← hQP]; rfl
  have hAK : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  let ιA : A →+* integralClosure A K := algebraMap A (integralClosure A K)
  have hιA : ∀ a, ιA a = Φ' (a ⊗ₜ[S] 1) := fun a => by
    apply Subtype.ext
    show algebraMap A K a = Φ (a ⊗ₜ[S] 1)
    rw [hΦtmul]; simp
  have hcompA : Q.comap ιA = IsLocalRing.maximalIdeal A := by
    have hle : IsLocalRing.maximalIdeal A ≤ Q.comap ιA := fun a ha => by
      rw [Ideal.mem_comap, hιA, hQP']
      exact hPA a ha
    exact ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
      (Ideal.comap_ne_top _ hQprime.ne_top) hle).symm
  have hQA : ∀ a : A, ιA a ∈ Q ↔ a ∈ IsLocalRing.maximalIdeal A := fun a => by
    rw [← hcompA]; rfl
  haveI hQmax : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap ιA
    Algebra.IsIntegral.isIntegral Q (by rw [hcompA]; infer_instance)
  let ιO : O →+* integralClosure A K :=
    Φ'.comp (Algebra.TensorProduct.includeRight : O →ₐ[S] A ⊗[S] O).toRingHom
  have hιO : ∀ o : O, ((ιO o : integralClosure A K) : K) = algebraMap L K (algebraMap O L o) := by
    intro o
    show Φ (1 ⊗ₜ[S] o) = _
    rw [hΦtmul]; simp [hf₂]
  have hcompO : Q.comap ιO = m := by
    have hle : m ≤ Q.comap ιO := fun o ho => by
      rw [Ideal.mem_comap]
      show Φ' (1 ⊗ₜ[S] o) ∈ Q
      rw [hQP']
      exact hPO o ho
    exact (hmmax.eq_of_le (Ideal.comap_ne_top _ hQprime.ne_top) hle).symm
  have hQO : ∀ o : O, ιO o ∈ Q ↔ o ∈ m := fun o => by
    rw [← hcompO]; rfl
  haveI : IsDedekindDomain (integralClosure A K) :=
    IsIntegralClosure.isDedekindDomain A F K (integralClosure A K)
  haveI hfin : Module.Finite A (integralClosure A K) :=
    IsIntegralClosure.finite A F K (integralClosure A K)
  haveI : IsFractionRing (integralClosure A K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A F K (integralClosure A K)
  have hmA_ne_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := fun h =>
    IsDiscreteValuationRing.not_isField A (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
  have hQ0 : Q ≠ ⊥ := by
    intro h
    apply hmA_ne_bot
    rw [← hcompA, h]
    exact Ideal.comap_bot_of_injective _ (fun x y hxy => hAK (congrArg Subtype.val hxy))
  have hm_ne_bot : m ≠ ⊥ := by
    intro h
    have hSinj : Function.Injective (algebraMap S O) := by
      intro x y hxy
      have := congrArg (algebraMap O L) hxy
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
      exact (FaithfulSMul.algebraMap_injective S L) this
    have : IsLocalRing.maximalIdeal S = ⊥ := by
      rw [← hmS, h]
      exact Ideal.comap_bot_of_injective _ hSinj
    exact IsDiscreteValuationRing.not_isField S (IsLocalRing.isField_iff_maximalIdeal_eq.mpr this)
  let v : HeightOneSpectrum (integralClosure A K) := ⟨Q, hQprime, hQ0⟩
  let vm : HeightOneSpectrum O := ⟨m, hmprime, hm_ne_bot⟩
  refine ⟨v, hfin, ?_, ?_⟩
  · intro x
    let vA : HeightOneSpectrum A := IsDiscreteValuationRing.maximalIdeal A
    refine (valuation_comap_le_one_iff (F := F) (K := K) vA v ιA
      (fun a => (IsScalarTower.algebraMap_apply A F K a).symm) hQA x).trans ?_
    constructor
    · intro hx
      have hall : ∀ w : HeightOneSpectrum A, w.valuation F x ≤ 1 := fun w => by
        have : w = vA := HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
        rw [this]
        exact hx
      exact HeightOneSpectrum.mem_integers_of_valuation_le_one F x hall
    · rintro ⟨a, rfl⟩
      exact HeightOneSpectrum.valuation_le_one vA a
  · intro y
    have k1 := valuation_comap_le_one_iff (F := L) (K := K) vm v ιO (fun o => (hιO o).symm) hQO y
    have k2 := valuation_le_one_iff_of_dominates (K := L) vm vR hOle hm_mem y
    exact k1.trans k2.symm

open WithZero in
/-- A `ℤᵐ⁰`-valued valuation taking the value `exp (-1)` is rank one discrete. -/
private theorem isRankOneDiscrete_of_exists_eq_exp_neg_one' {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) (hv : ∃ g, v g = exp (-1 : ℤ)) : v.IsRankOneDiscrete := by
  obtain ⟨g, hval⟩ := hv
  refine ⟨⟨Units.mk0 (exp (-1)) exp_ne_zero, le_antisymm ?_ ?_, ?_⟩⟩
  · rw [Subgroup.zpowers_le]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨g, by simpa using hval⟩
  · intro γ _
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨-(γ : ℤᵐ⁰).log, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_zsmul, smul_neg, smul_eq_mul, mul_one,
      neg_neg, exp_log γ.ne_zero]
  · change exp (-1 : ℤ) < 1
    rw [← exp_zero, exp_lt_exp]
    omega

/-- The valuation ring of a valuation of the fraction field of a finite module over a ring
essentially of finite type over `k`, given as a localization of the integral closure, is
essentially of finite type over `k`. -/
private theorem essFiniteType_valuation_le_one {k A K : Type u} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Algebra k A] [Algebra.EssFiniteType k A] [Algebra A K] [Algebra k K]
    [IsScalarTower k A K] [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] [Module.Finite A (integralClosure A K)]
    (v : HeightOneSpectrum (integralClosure A K)) :
    ∃ (S₁ : Type u) (_ : CommRing S₁) (_ : Algebra k S₁) (_ : Algebra.EssFiniteType k S₁)
      (φ : S₁ →ₐ[k] K), ∀ g : K, v.valuation K g ≤ 1 ↔ g ∈ φ.range := by
  let Ā := integralClosure A K
  letI : Algebra k Ā := ((algebraMap A Ā).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A Ā := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let S₁ := HeightOneSpectrum.valuationSubringAtPrime K v
  letI : Algebra k S₁ := ((algebraMap Ā S₁).comp (algebraMap k Ā)).toAlgebra
  haveI : IsScalarTower k Ā S₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType A Ā := Algebra.EssFiniteType.of_finiteType A Ā
  haveI : Algebra.EssFiniteType k Ā := Algebra.EssFiniteType.comp k A Ā
  haveI : Algebra.EssFiniteType Ā S₁ :=
    Algebra.EssFiniteType.of_isLocalization S₁ v.asIdeal.primeCompl
  haveI : Algebra.EssFiniteType k S₁ := Algebra.EssFiniteType.comp k Ā S₁
  let φ : S₁ →ₐ[k] K :=
    { S₁.toSubring.subtype with
      commutes' := fun c => by
        change ((algebraMap Ā S₁ (algebraMap A Ā (algebraMap k A c)) : S₁) : K) = algebraMap k K c
        rw [IsScalarTower.algebraMap_apply k A K]
        rfl }
  refine ⟨S₁, inferInstance, inferInstance, inferInstance, φ, fun g => ?_⟩
  rw [← Valuation.mem_valuationSubring_iff,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  constructor
  · intro hg
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact s.2

/-- If `w ∘ (F → K)` and `v` have the same valuation ring, then `w ∘ (F → K)` is `< 1` wherever `v`
is. -/
private theorem lt_one_of_le_one_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (v : Valuation F ℤᵐ⁰) (w : Valuation K ℤᵐ⁰)
    (h : ∀ x : F, w (algebraMap F K x) ≤ 1 ↔ v x ≤ 1) :
    ∀ x : F, v x < 1 → w (algebraMap F K x) < 1 := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    simp
  have h1 : ¬ v x⁻¹ ≤ 1 := by
    rw [map_inv₀, not_le]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr (by simpa using hx0), hx⟩
  have h2 : ¬ w (algebraMap F K x⁻¹) ≤ 1 := fun h' => h1 ((h _).mp h')
  rw [map_inv₀, map_inv₀, not_le] at h2
  have h3 : 0 < w (algebraMap F K x) := zero_lt_iff.mpr (by simpa using hx0)
  by_contra hcon
  exact h2.not_ge ((inv_le_one₀ h3).mpr (not_lt.mp hcon))

open WithZero in
/-- If the valuation rings of `w ∘ (F → K)` and of a normalized discrete `vA` agree, and `w` is
normalized, then `w ∘ (F → K) = vA ^ e` for some `e > 0`. -/
private theorem exists_pow_of_le_one_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (vA : Valuation F ℤᵐ⁰) (w : Valuation K ℤᵐ⁰)
    (hA : ∃ g, vA g = exp (-1 : ℤ))
    (h : ∀ x : F, w (algebraMap F K x) ≤ 1 ↔ vA x ≤ 1) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : F, w (algebraMap F K x) = vA x ^ e := by
  obtain ⟨ϖ, hϖ⟩ := hA
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hlt := lt_one_of_le_one_iff vA w h
  have hwϖ : w (algebraMap F K ϖ) < 1 :=
    hlt ϖ (by rw [hϖ, ← exp_zero, exp_lt_exp]; norm_num)
  have hwϖ0 : w (algebraMap F K ϖ) ≠ 0 := by simpa using hϖ0
  set c := w (algebraMap F K ϖ) with hc
  have hlog : c.log < 0 := by
    rw [← exp_lt_exp, exp_log hwϖ0, exp_zero]; exact hwϖ
  obtain ⟨e, he0, hlogeq⟩ : ∃ e : ℕ, 0 < e ∧ c.log = -(e : ℤ) :=
    ⟨(-c.log).toNat, by omega, by omega⟩
  have hcexp : c = exp (-(e : ℤ)) := by rw [← hlogeq]; exact (exp_log hwϖ0).symm
  refine ⟨e, he0, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp only [map_zero]
    rw [zero_pow he0.ne']
  have hvx0 : vA x ≠ 0 := by simpa using hx0
  set n : ℤ := (vA x).log with hn
  have hvx : vA x = exp n := (exp_log hvx0).symm
  have hy : vA (x * ϖ ^ n) = 1 := by
    rw [map_mul, map_zpow₀, hϖ, ← exp_zsmul, hvx, ← exp_add]
    simp
  have hy0 : x * ϖ ^ n ≠ 0 := mul_ne_zero hx0 (zpow_ne_zero _ hϖ0)
  have hy1 : w (algebraMap F K (x * ϖ ^ n)) = 1 := by
    have h1 : w (algebraMap F K (x * ϖ ^ n)) ≤ 1 := (h _).mpr hy.le
    have h2 : w (algebraMap F K (x * ϖ ^ n)⁻¹) ≤ 1 := (h _).mpr (by rw [map_inv₀, hy]; simp)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : 0 < w (algebraMap F K (x * ϖ ^ n)) :=
      zero_lt_iff.mpr ((w.ne_zero_iff).mpr ((map_ne_zero (algebraMap F K)).mpr hy0))
    exact le_antisymm h1 ((inv_le_one₀ h3).mp h2)
  have hxy : x = (x * ϖ ^ n) * ϖ ^ (-n) := by
    rw [mul_assoc, ← zpow_add₀ hϖ0]; simp
  have hwx : w (algebraMap F K x) = c ^ (-n) := by
    conv_lhs => rw [hxy]
    rw [map_mul, map_mul, hy1, one_mul, map_zpow₀, map_zpow₀]
  rw [hwx, hvx]
  rw [hcexp, ← exp_zsmul, ← exp_nsmul]
  congr 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

open WithZero in
/-- **A valuation of `K` dominating two given valuations.** Let `k₁ ⊆ F, L ⊆ K` be fields with
`K / F` and `L / k₁` finite and `F ⊗[k₁] L → K` injective, `vS` a normalized discrete valuation
of `k₁`, `vA` a normalized discrete valuation of `F` and `vR` a valuation of `L` both dominating
`vS`, with the valuation ring of `vA` essentially of finite type over `k`. Then there is a
normalized discrete valuation `w` of `K`, with essentially finite type valuation ring, whose
restriction to `F` is a positive power of `vA` and whose restriction to `L` has the valuation
ring of `vR`. -/
private theorem exists_valuation_over_both
    {k k₁ F L K : Type u} [Field k] [Field k₁] [Field F] [Field L] [Field K]
    [Algebra k₁ F] [Algebra k₁ L] [Algebra F K] [Algebra L K] [Algebra k₁ K]
    [IsScalarTower k₁ F K] [IsScalarTower k₁ L K]
    [Algebra k F] [Algebra k K] [IsScalarTower k F K]
    [CharZero k₁] [CharZero F] [Module.Finite F K] [Module.Finite k₁ L]
    (vS : Valuation k₁ ℤᵐ⁰) (vA : Valuation F ℤᵐ⁰) (vR : Valuation L ℤᵐ⁰)
    (hS₁ : ∃ g, vS g = exp (-1 : ℤ)) (hA₁ : ∃ g, vA g = exp (-1 : ℤ))
    (hSA : ∀ g : k₁, vS g ≤ 1 → vA (algebraMap k₁ F g) ≤ 1)
    (hSA' : ∀ g : k₁, vS g < 1 → vA (algebraMap k₁ F g) < 1)
    (hSR : ∀ g : k₁, vS g ≤ 1 → vR (algebraMap k₁ L g) ≤ 1)
    (hSR' : ∀ g : k₁, vS g < 1 → vR (algebraMap k₁ L g) < 1)
    (hdisj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K)))
    (hvA : ∃ (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra k S₀) (_ : Algebra.EssFiniteType k S₀)
      (φ : S₀ →ₐ[k] F), ∀ g, vA g ≤ 1 ↔ g ∈ φ.range) :
    ∃ w : Valuation K ℤᵐ⁰, (∃ g, w g = exp (-1 : ℤ)) ∧
      (∃ e : ℕ, 0 < e ∧ ∀ x : F, w (algebraMap F K x) = vA x ^ e) ∧
      (∀ y : L, w (algebraMap L K y) ≤ 1 ↔ vR y ≤ 1) ∧
      (∃ (S₁ : Type u) (_ : CommRing S₁) (_ : Algebra k S₁) (_ : Algebra.EssFiniteType k S₁)
        (φ : S₁ →ₐ[k] K), ∀ g, w g ≤ 1 ↔ g ∈ φ.range) := by
  classical
  haveI : vS.IsRankOneDiscrete := isRankOneDiscrete_of_exists_eq_exp_neg_one' vS hS₁
  haveI : vA.IsRankOneDiscrete := isRankOneDiscrete_of_exists_eq_exp_neg_one' vA hA₁
  let S := vS.valuationSubring
  let A := vA.valuationSubring
  haveI : IsDiscreteValuationRing S := inferInstanceAs (IsDiscreteValuationRing vS.valuationSubring)
  haveI : IsDiscreteValuationRing A := inferInstanceAs (IsDiscreteValuationRing vA.valuationSubring)
  have hSmem : ∀ s : S, vS (s : k₁) ≤ 1 := fun s => (vS.mem_valuationSubring_iff _).mp s.2
  let σ : S →+* A := ((algebraMap k₁ F).comp S.toSubring.subtype).codRestrict A.toSubring
    (fun s => (vA.mem_valuationSubring_iff _).mpr (hSA s (hSmem s)))
  letI : Algebra S A := σ.toAlgebra
  letI : Algebra S F := ((algebraMap k₁ F).comp (algebraMap S k₁)).toAlgebra
  haveI : IsScalarTower S k₁ F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra S L := ((algebraMap k₁ L).comp (algebraMap S k₁)).toAlgebra
  haveI : IsScalarTower S k₁ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra S K := ((algebraMap k₁ K).comp (algebraMap S k₁)).toAlgebra
  haveI : IsScalarTower S k₁ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (fun s => by
    change algebraMap k₁ K (algebraMap S k₁ s) =
      algebraMap L K (algebraMap k₁ L (algebraMap S k₁ s))
    exact IsScalarTower.algebraMap_apply k₁ L K _)
  haveI : IsScalarTower S F K := IsScalarTower.of_algebraMap_eq (fun s => by
    change algebraMap k₁ K (algebraMap S k₁ s) =
      algebraMap F K (algebraMap k₁ F (algebraMap S k₁ s))
    exact IsScalarTower.algebraMap_apply k₁ F K _)
  letI : Algebra A K := ((algebraMap F K).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S A K := IsScalarTower.of_algebraMap_eq (fun s => by
    change algebraMap k₁ K (algebraMap S k₁ s) =
      algebraMap F K (algebraMap A F (σ s))
    exact IsScalarTower.algebraMap_apply k₁ F K _)
  haveI : IsLocalHom (algebraMap S A) := ⟨fun s hs => by
    by_contra hns
    have h1 : vS (s : k₁) < 1 :=
      Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hns
    have h2 : vA (algebraMap k₁ F (s : k₁)) < 1 := hSA' _ h1
    have h3 : ¬ IsUnit (σ s) := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr h2
    exact h3 hs⟩
  haveI : IsDedekindDomain (integralClosure A K) :=
    IsIntegralClosure.isDedekindDomain A F K (integralClosure A K)
  haveI : IsFractionRing (integralClosure A K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A F K (integralClosure A K)
  obtain ⟨v, hfin, hF, hL⟩ := exists_dvr_ext (k₁ := k₁) (F := F) (L := L) (K := K) (S := S) (A := A)
    vR (fun s => hSR _ (hSmem s)) (fun s hs => by
      apply hSR'
      have : ¬ IsUnit s := (IsLocalRing.mem_maximalIdeal s).mp hs
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp this) hdisj
  have hF' : ∀ x : F, v.valuation K (algebraMap F K x) ≤ 1 ↔ vA x ≤ 1 := fun x => by
    rw [hF x, ← vA.mem_valuationSubring_iff]
    refine ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rintro ⟨a, rfl⟩
    exact a.2
  refine ⟨v.valuation K, HeightOneSpectrum.valuation_exists_uniformizer K v,
    exists_pow_of_le_one_iff vA _ hA₁ hF', hL, ?_⟩
  obtain ⟨S₀, _, _, _, φ₀, hφ₀⟩ := hvA
  have hk : ∀ c : k, algebraMap k F c ∈ A := fun c =>
    (vA.mem_valuationSubring_iff _).mpr ((hφ₀ _).mpr ⟨algebraMap k S₀ c, φ₀.commutes c⟩)
  letI : Algebra k A := ((algebraMap k F).codRestrict A.toSubring hk).toAlgebra
  haveI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap k K c = algebraMap F K (algebraMap k F c)
    exact IsScalarTower.algebraMap_apply k F K c)
  haveI : Algebra.EssFiniteType k A := by
    let ψ : S₀ →ₐ[k] A :=
      { (φ₀.toRingHom).codRestrict A.toSubring
          (fun s => (vA.mem_valuationSubring_iff _).mpr ((hφ₀ _).mpr ⟨s, rfl⟩)) with
        commutes' := fun c => Subtype.ext (φ₀.commutes c) }
    refine Algebra.EssFiniteType.of_surjective ψ (fun a => ?_)
    obtain ⟨s, hs⟩ := (hφ₀ _).mp ((vA.mem_valuationSubring_iff _).mp a.2)
    exact ⟨s, Subtype.ext hs⟩
  haveI := hfin
  exact essFiniteType_valuation_le_one (k := k) (A := A) (K := K) v

/-- If `F ⊗[k₁] L` is a domain, finite over `F`, then `F ⊗[k₁] L → K` is injective. -/
private theorem injective_productMap_of_isDomain {k₁ F L K : Type u} [Field k₁] [Field F]
    [Field L] [Field K] [Algebra k₁ F] [Algebra k₁ L] [Algebra F K] [Algebra L K] [Algebra k₁ K]
    [IsScalarTower k₁ F K] [IsScalarTower k₁ L K] [Module.Finite k₁ L]
    (h : IsDomain (F ⊗[k₁] L)) :
    Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K)) := by
  set Φ := Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K) with hΦ
  haveI : IsArtinianRing (F ⊗[k₁] L) := IsArtinianRing.of_finite F _
  haveI hmax : (⊥ : Ideal (F ⊗[k₁] L)).IsMaximal :=
    IsArtinianRing.isMaximal_of_isPrime ⊥
  have hker : RingHom.ker (Φ : F ⊗[k₁] L →+* K) = ⊥ := by
    have hne : RingHom.ker (Φ : F ⊗[k₁] L →+* K) ≠ ⊤ := RingHom.ker_ne_top _
    exact (hmax.eq_of_le hne bot_le).symm
  exact (RingHom.injective_iff_ker_eq_bot (Φ : F ⊗[k₁] L →+* K)).mpr hker

/-- If `k₁ → L` is surjective, then `F ⊗[k₁] L → K` is injective. -/
private theorem injective_productMap_of_surjective {k₁ F L K : Type u} [Field k₁] [Field F]
    [Field L] [Field K] [Algebra k₁ F] [Algebra k₁ L] [Algebra F K] [Algebra L K] [Algebra k₁ K]
    [IsScalarTower k₁ F K] [IsScalarTower k₁ L K]
    (h : Function.Surjective (algebraMap k₁ L)) :
    Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K)) := by
  set Φ := Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom k₁ F K) (IsScalarTower.toAlgHom k₁ L K) with hΦ
  have key : ∀ x : F ⊗[k₁] L, ∃ a : F, x = a ⊗ₜ[k₁] (1 : L) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a l =>
      obtain ⟨c, rfl⟩ := h l
      refine ⟨c • a, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [TensorProduct.add_tmul]⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := key x
  have : Φ (a ⊗ₜ[k₁] (1 : L)) = algebraMap F K a := by simp [hΦ]
  rw [this] at hx
  have ha : a = 0 := (algebraMap F K).injective (by rw [hx, map_zero])
  rw [ha, TensorProduct.zero_tmul]

end Helpers

section GeometricHelpers

open TensorProduct Limits

/-- **The function field of a base change of a contraction.** If `f : X ⟶ Y` is a contraction and
`α : Y' ⟶ Y` a dominant morphism from a variety `Y'` with `k(Y')` finite over `k(Y)`, then
`k(X) ⊗[k(Y)] k(Y')` is a domain: it is the function field of the (integral) closure of the
generic fibre of `f`, base changed to `k(Y')`. -/
private theorem isDomain_tensor_functionField_of_isContraction {k : Type u} [Field k] [CharZero k]
    {X Y Y' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y}
    (hf : MMP.Flips.IsContraction k sY sX f) [IsNormal X] [IsIntegral X] [IsIntegral Y]
    [IsIntegral Y']
    {sY' : Y' ⟶ Spec (.of k)} (hY' : MMP.Mori.IsVariety k sY') (α : Y' ⟶ Y) [IsDominant α]
    [IsDominant f]
    (hα : letI := MMP.Mori.functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField) :
    letI := MMP.Mori.functionFieldMapAlgebra f
    letI := MMP.Mori.functionFieldMapAlgebra α
    IsDomain (X.functionField ⊗[Y.functionField] Y'.functionField) := by
  have hZ := MMP.Flips.IsContraction.isVariety_subscheme_vanishingIdeal_closure_range hf hY' α
  let g : pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α) ⟶ pullback f α :=
    pullback.map _ _ _ _ (𝟙 X) (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp)
  let Z := Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range g), isClosed_closure⟩
  have hZ' : MMP.Mori.IsVariety k (Z.subschemeι ≫ pullback.snd f α ≫ sY') := hZ
  haveI : IsIntegral Z.subscheme := hZ'.toIsIntegral
  haveI : PerfectField Y.functionField := by
    letI := MMP.Mori.functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  have hrange : ∀ t : ↥(pullback f α), pullback.snd f α t = genericPoint Y' →
      t ∈ Set.range Z.subschemeι := by
    intro t ht
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    refine subset_closure ?_
    rw [Scheme.Pullback.range_map]
    exact ⟨⟨pullback.fst f α t, by simp⟩, ⟨IsLocalRing.closedPoint _,
      Scheme.fromSpecStalk_closedPoint.trans ht.symm⟩⟩
  have hdom : IsDominant (Z.subschemeι ≫ pullback.fst f α) := by
    obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := α)
      (genericPoint X) (genericPoint Y')
      (by rw [apply_genericPoint_eq_genericPoint f, apply_genericPoint_eq_genericPoint α])
    obtain ⟨z, hz⟩ := hrange t ht2
    have hmem : genericPoint X ∈ Set.range (Z.subschemeι ≫ pullback.fst f α) :=
      ⟨z, by rw [Scheme.Hom.comp_apply, hz, ht1]⟩
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_closure_eq]
    refine Set.eq_univ_of_univ_subset ?_
    have h1 : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X |>.def
    rw [← h1]
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  obtain ⟨-, e, -⟩ := MMP.Flips.core (f := f) (α := α) (Z := Z.subscheme) Z.subschemeι
    Z.subschemeι hα hrange rfl
    (MMP.Flips.residueFieldMap_surjective _ _
      (IsPreimmersion.toSurjectiveOnStalks.stalkMap_surjective _))
  exact Function.Injective.isDomain e.toRingHom e.injective

/-- The valuation of a prime divisor `E` of `Z`, pulled back along a dominant `h : Z ⟶ Y`,
dominates the local ring of `Y` at `h(η_E)`. -/
private theorem valuation_functionFieldMap_stalk_le {Z Y : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Y] (E : MMP.Mori.PrimeDivisor Z) (h : Z ⟶ Y)
    [IsDominant h] (y : Y) (hy : h E.genericPoint = y) (a : Y.presheaf.stalk y) :
    E.divisorialValuation (functionFieldMap h (algebraMap _ Y.functionField a)) ≤ 1 ∧
      (a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) →
        E.divisorialValuation (functionFieldMap h (algebraMap _ Y.functionField a)) < 1) := by
  subst hy
  rw [MMP.Mori.functionFieldMap_algebraMap_stalk h E.genericPoint a]
  refine ⟨(E.divisorialValuation_le_one_iff _).mpr ⟨_, rfl⟩, fun ha => ?_⟩
  rw [E.divisorialValuation_algebraMap_lt_one_iff]
  exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
    (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_of_map_unit _ _ hu)

/-- If `h : Z ⟶ Y` is dominant and `h(η_E) = η_P` for prime divisors `E` of `Z` and `P` of `Y`,
then `ord_E ∘ h^*` is `≤ 1` (resp. `< 1`) wherever `ord_P` is. -/
private theorem divisorialValuation_functionFieldMap_le {Z Y : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (E : MMP.Mori.PrimeDivisor Z) (h : Z ⟶ Y) [IsDominant h] (P : MMP.Mori.PrimeDivisor Y)
    (hy : h E.genericPoint = P.genericPoint) (g : Y.functionField) :
    (P.divisorialValuation g ≤ 1 → E.divisorialValuation (functionFieldMap h g) ≤ 1) ∧
      (P.divisorialValuation g < 1 → E.divisorialValuation (functionFieldMap h g) < 1) := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨a, rfl⟩ := (P.divisorialValuation_le_one_iff g).mp hg
    exact (valuation_functionFieldMap_stalk_le E h P.genericPoint hy a).1
  · obtain ⟨a, rfl⟩ := (P.divisorialValuation_le_one_iff g).mp hg.le
    exact (valuation_functionFieldMap_stalk_le E h P.genericPoint hy a).2
      ((P.divisorialValuation_algebraMap_lt_one_iff a).mp hg)

end GeometricHelpers

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

/-- The valuation ring of a divisor `E` over a `k`-variety `X` is the image of an essentially
finite type `k`-algebra in `k(X)`. -/
theorem exists_essFiniteType_valuation_le_one {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] (E : ProperDivisorOver k sX) :
    letI := functionFieldAlgebra sX
    ∃ (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra k S₀) (_ : Algebra.EssFiniteType k S₀)
      (φ : S₀ →ₐ[k] X.functionField), ∀ g, E.valuation g ≤ 1 ↔ g ∈ φ.range := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  letI algkF : Algebra k X.functionField := functionFieldAlgebra sX
  letI algkZ : Algebra k E.Y.functionField := functionFieldAlgebra (E.f ≫ sX)
  letI algFZ : Algebra X.functionField E.Y.functionField := functionFieldMapAlgebra E.f
  haveI : IsScalarTower k X.functionField E.Y.functionField :=
    isScalarTower_functionFieldMap sX E.f
  letI := stalkAlgebra (E.f ≫ sX) E.E.genericPoint
  haveI := isScalarTower_stalk_functionField (E.f ≫ sX) E.E.genericPoint
  haveI : LocallyOfFiniteType (E.f ≫ sX) := E.isNormalVariety.1.toLocallyOfFiniteType
  let ι : X.functionField ≃ₐ[k] E.Y.functionField :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (functionFieldMap E.f)
      (IsBirationalMorphism.functionFieldMap_bijective E.isBirationalMorphism))
      (fun c => (IsScalarTower.algebraMap_apply k X.functionField E.Y.functionField c).symm)
  refine ⟨E.Y.presheaf.stalk E.E.genericPoint, inferInstance, inferInstance,
    MMP.Flips.ProperDivisorOver.essFiniteType_stalkAlgebra (E.f ≫ sX) E.E.genericPoint,
    ι.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ E.Y.functionField), fun g => ?_⟩
  change E.E.divisorialValuation (functionFieldMap E.f g) ≤ 1 ↔ _
  rw [E.E.divisorialValuation_le_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change ι.symm (algebraMap _ E.Y.functionField a) = g
    rw [ha]
    exact ι.symm_apply_apply g
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change algebraMap _ E.Y.functionField a = ι (ι.symm (algebraMap _ E.Y.functionField a))
    rw [AlgEquiv.apply_symm_apply]

/-- **Lifting a divisor along a finite base change.** Let `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂` be proper
surjective morphisms of normal varieties over a field of characteristic zero, `τ : Y₂ ⟶ Y₁` finite
surjective and `ν : X₂ ⟶ X₁` proper, generically finite and surjective with `ν ≫ f₁ = f₂ ≫ τ`, and
assume that `f₁` is a contraction or `τ` is an isomorphism. Let `P₂` be a prime divisor of `Y₂` and
`(Z, g, E)` a divisor over `X₁` with `f₁(g(η_E)) = τ(η_{P₂})`. Then there are a divisor
`(Z', g', E')` over `X₂` and `e ≥ 1` with `ord_{E'}(ν^* h) = ord_E(h)^e` for `h ∈ k(X₁)` and
`f₂(g'(η_{E'})) = η_{P₂}`. -/
@[mmp "lem_cbf_finite_base_change_valuation_lift"]
public theorem exists_lift_of_finiteBaseChange {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁] (hX₁ : IsNormalVariety k sX₁)
    {Y₁ : Scheme.{u}} {sY₁ : Y₁ ⟶ Spec (.of k)} [IsIntegral Y₁] [IsLocallyNoetherian Y₁]
    [IsNormal Y₁] [CompactSpace Y₁] [LocallyOfFiniteType sY₁] (hY₁ : IsNormalVariety k sY₁)
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsProper f₁] [Surjective f₁] (hf₁ : f₁ ≫ sY₁ = sX₁)
    (f₂ : X₂ ⟶ Y₂) [IsProper f₂] [Surjective f₂]
    (τ : Y₂ ⟶ Y₁) [IsFinite τ] [Surjective τ] (hY₂ : IsNormalVariety k (τ ≫ sY₁))
    (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν] (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ) (hf₁τ : IsContraction k sY₁ sX₁ f₁ ∨ IsIso τ)
    (P₂ : Mori.PrimeDivisor Y₂) (E : ProperDivisorOver k sX₁)
    (hE : f₁ (E.f E.E.genericPoint) = τ P₂.genericPoint) :
    ∃ (E' : ProperDivisorOver k (ν ≫ sX₁)) (e : ℕ), 0 < e ∧
      (∀ h : X₁.functionField, E'.valuation (functionFieldMap ν h) = E.valuation h ^ e) ∧
      f₂ (E'.f E'.E.genericPoint) = P₂.genericPoint := by
  classical
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  letI algFA : Algebra Y₁.functionField X₁.functionField := functionFieldMapAlgebra f₁
  letI algYL : Algebra Y₁.functionField Y₂.functionField := functionFieldMapAlgebra τ
  letI algFK : Algebra X₁.functionField X₂.functionField := functionFieldMapAlgebra ν
  letI algLK : Algebra Y₂.functionField X₂.functionField := functionFieldMapAlgebra f₂
  letI algk₁K : Algebra Y₁.functionField X₂.functionField :=
    ((functionFieldMap ν).comp (functionFieldMap f₁)).toAlgebra
  haveI : IsScalarTower Y₁.functionField X₁.functionField X₂.functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcongr : ∀ (g g' : X₂ ⟶ Y₁) [IsDominant g] [IsDominant g'], g = g' →
      functionFieldMap g = functionFieldMap g' := by
    rintro g g' _ _ rfl
    rfl
  haveI : IsScalarTower Y₁.functionField Y₂.functionField X₂.functionField :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change functionFieldMap ν (functionFieldMap f₁ c) =
        functionFieldMap f₂ (functionFieldMap τ c)
      rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply ν f₁,
        MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply f₂ τ,
        hcongr _ _ hcomm])
  letI algkF : Algebra k X₁.functionField := functionFieldAlgebra sX₁
  letI algkK : Algebra k X₂.functionField := functionFieldAlgebra (ν ≫ sX₁)
  haveI : IsScalarTower k X₁.functionField X₂.functionField :=
    isScalarTower_functionFieldMap sX₁ ν
  letI algkY : Algebra k Y₁.functionField := functionFieldAlgebra sY₁
  have hcharY : CharZero Y₁.functionField :=
    charZero_of_injective_algebraMap (algebraMap k Y₁.functionField).injective
  have hcharX : CharZero X₁.functionField :=
    charZero_of_injective_algebraMap (algebraMap k X₁.functionField).injective
  have hτfin : Module.Finite Y₁.functionField Y₂.functionField := by
    have h := MMP.moduleFinite_functionField_of_isFinite τ
    rw [MMP.Mori.dominantFunctionFieldMap_eq_functionFieldMap] at h
    exact h
  obtain ⟨P₁, -, hP₁⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_image_of_isFinite hY₁.1 τ P₂
  have hy : (E.f ≫ f₁) E.E.genericPoint = P₁.genericPoint := by
    rw [Scheme.Hom.comp_apply, hE, hP₁]
  haveI := P₁.isDiscreteValuationRing_localRing
  have hS₁ : ∃ g, P₁.divisorialValuation g = WithZero.exp (-1 : ℤ) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P₁.localRing
    exact ⟨algebraMap P₁.localRing Y₁.functionField ϖ,
      P₁.divisorialValuation_algebraMap_of_irreducible hϖ⟩
  have hA₁ : ∃ g, E.valuation g = WithZero.exp (-1 : ℤ) := by
    haveI := E.E.isDiscreteValuationRing_localRing
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E.E.localRing
    obtain ⟨g, hg⟩ := (IsBirationalMorphism.functionFieldMap_bijective E.isBirationalMorphism).2
      (algebraMap E.E.localRing E.Y.functionField ϖ)
    refine ⟨g, ?_⟩
    change E.E.divisorialValuation (functionFieldMap E.f g) = _
    rw [hg]
    exact E.E.divisorialValuation_algebraMap_of_irreducible hϖ
  have hEval : ∀ g : Y₁.functionField,
      E.valuation (algebraMap Y₁.functionField X₁.functionField g) =
        E.E.divisorialValuation (functionFieldMap (E.f ≫ f₁) g) := fun g => by
    change E.E.divisorialValuation (functionFieldMap E.f (functionFieldMap f₁ g)) = _
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply E.f f₁]
  have hSA : ∀ g : Y₁.functionField, P₁.divisorialValuation g ≤ 1 →
      E.valuation (algebraMap Y₁.functionField X₁.functionField g) ≤ 1 := fun g hg => by
    rw [hEval]
    exact (divisorialValuation_functionFieldMap_le E.E (E.f ≫ f₁) P₁ hy g).1 hg
  have hSA' : ∀ g : Y₁.functionField, P₁.divisorialValuation g < 1 →
      E.valuation (algebraMap Y₁.functionField X₁.functionField g) < 1 := fun g hg => by
    rw [hEval]
    exact (divisorialValuation_functionFieldMap_le E.E (E.f ≫ f₁) P₁ hy g).2 hg
  have hSR : ∀ g : Y₁.functionField, P₁.divisorialValuation g ≤ 1 →
      P₂.divisorialValuation (algebraMap Y₁.functionField Y₂.functionField g) ≤ 1 := fun g hg =>
    (divisorialValuation_functionFieldMap_le P₂ τ P₁ hP₁ g).1 hg
  have hSR' : ∀ g : Y₁.functionField, P₁.divisorialValuation g < 1 →
      P₂.divisorialValuation (algebraMap Y₁.functionField Y₂.functionField g) < 1 := fun g hg =>
    (divisorialValuation_functionFieldMap_le P₂ τ P₁ hP₁ g).2 hg
  have hdisj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom Y₁.functionField X₁.functionField X₂.functionField)
      (IsScalarTower.toAlgHom Y₁.functionField Y₂.functionField X₂.functionField)) := by
    rcases hf₁τ with hc | hiso
    · exact injective_productMap_of_isDomain
        (isDomain_tensor_functionField_of_isContraction hc hY₂.1 τ hτfin)
    · haveI : IsIso τ := hiso
      exact injective_productMap_of_surjective
        ((IsBirationalMorphism.functionFieldMap_bijective (isBirationalMorphism_of_isIso τ)).2)
  have hvA := E.exists_essFiniteType_valuation_le_one
  haveI := hcharY
  haveI := hcharX
  haveI : Module.Finite X₁.functionField X₂.functionField := hν
  obtain ⟨w, ⟨g₀, hg₀⟩, ⟨e, he, hwe⟩, hwL, S₁, _, _, _, φ, hφ⟩ :=
    exists_valuation_over_both (k := k) (k₁ := Y₁.functionField) (F := X₁.functionField)
      (L := Y₂.functionField) (K := X₂.functionField) P₁.divisorialValuation E.valuation
      P₂.divisorialValuation hS₁ hA₁ hSA hSA' hSR hSR' hdisj hvA
  have hlt1 : ∀ y : Y₂.functionField, P₂.divisorialValuation y < 1 →
      w (algebraMap Y₂.functionField X₂.functionField y) < 1 :=
    lt_one_of_le_one_iff _ _ hwL
  set x₁ : X₁ := E.f E.E.genericPoint with hx₁
  have hη : ν (genericPoint X₂) ⤳ x₁ := by
    rw [apply_genericPoint_eq_genericPoint ν]
    exact genericPoint_specializes x₁
  have hwle : ∀ z : X₁.functionField, E.valuation z ≤ 1 → w (functionFieldMap ν z) ≤ 1 :=
    fun z hz => by
      rw [show functionFieldMap ν z = algebraMap X₁.functionField X₂.functionField z from rfl,
        hwe]
      exact pow_le_one' hz e
  have hwlt : ∀ z : X₁.functionField, E.valuation z < 1 → w (functionFieldMap ν z) < 1 :=
    fun z hz => by
      rw [show functionFieldMap ν z = algebraMap X₁.functionField X₂.functionField z from rfl,
        hwe]
      exact pow_lt_one' hz he.ne'
  have hEle := MMP.Positivity.DivisorOver.valuation_algebraMap_le_one E.toDivisorOver x₁ rfl
  have hElt := MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one E.toDivisorOver x₁ rfl
  have hequiv := Valuation.isEquiv_valuation_valuationSubring w
  haveI hvar₂ : AlgebraicGeometry.IsVariety k (ν ≫ sX₁) := hX₂.1
  obtain ⟨x₂, hx₂ν, hx₂le, hx₂lt, -⟩ := (MMP.existsUnique_center_of_isProper hX₂.1 hX₁.1 ν rfl).1
    w.valuationSubring
    (fun c => (w.mem_valuationSubring_iff _).mpr ((hφ _).mpr ⟨algebraMap k S₁ c, φ.commutes c⟩))
    x₁ hη
    (fun a => by
      rw [← MMP.functionFieldMap_algebraMap_stalkSpecializes ν x₁ hη a]
      exact hequiv.le_one_iff_le_one.mp (hwle _ (hEle a)))
    (fun a ha => by
      rw [← MMP.functionFieldMap_algebraMap_stalkSpecializes ν x₁ hη a]
      exact hequiv.lt_one_iff_lt_one.mp (hwlt _ (hElt a ha)))
  have hle₂ : ∀ a : X₂.presheaf.stalk x₂,
      w (algebraMap _ X₂.functionField a) ≤ 1 := fun a => hequiv.le_one_iff_le_one.mpr (hx₂le a)
  have hlt₂ : ∀ a ∈ IsLocalRing.maximalIdeal (X₂.presheaf.stalk x₂),
      w (algebraMap _ X₂.functionField a) < 1 := fun a ha =>
    hequiv.lt_one_iff_lt_one.mpr (hx₂lt a ha)
  obtain ⟨D, -, hDv, hDx⟩ :=
    MMP.Flips.exists_properDivisorOver_isProjective_of_dominates_of_essFiniteType (ν ≫ sX₁)
      ⟨S₁, inferInstance, inferInstance, inferInstance, φ, hφ⟩ hg₀ x₂ hle₂ hlt₂
  refine ⟨D, e, he, fun h => ?_, ?_⟩
  · rw [hDv]
    exact hwe h
  · rw [hDx]
    haveI : IsSeparated (τ ≫ sY₁) := hY₂.1.toIsSeparated
    refine MMP.eq_of_dominates (τ ≫ sY₁)
      (w.comap (algebraMap Y₂.functionField X₂.functionField)) (fun a => ?_) (fun a ha => ?_)
      (fun a => ?_) (fun a ha => ?_)
    · change w (functionFieldMap f₂ (algebraMap _ Y₂.functionField a)) ≤ 1
      rw [MMP.Mori.functionFieldMap_algebraMap_stalk f₂ x₂ a]
      exact hle₂ _
    · change w (functionFieldMap f₂ (algebraMap _ Y₂.functionField a)) < 1
      rw [MMP.Mori.functionFieldMap_algebraMap_stalk f₂ x₂ a]
      exact hlt₂ _ ((IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_of_map_unit _ _ hu))
    · exact (hwL _).mpr ((P₂.divisorialValuation_le_one_iff _).mpr ⟨a, rfl⟩)
    · exact hlt1 _ ((P₂.divisorialValuation_algebraMap_lt_one_iff a).mpr ha)

end MMP.Flips.ProperDivisorOver
