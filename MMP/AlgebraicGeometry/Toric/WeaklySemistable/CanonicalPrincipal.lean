module
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormOrder
public import MMP.AlgebraicGeometry.Toric.CharacterDivisor
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponentRay
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The canonical divisor of a weakly semistable toric variety is principal

Let `(σ, φ)` be a weakly semistable cone, with `σ ⊆ N_ℝ` a strictly convex rational polyhedral
cone and `φ : N → ℤ^k`, let `ψ = ψ_φ = φ^*(e₁* + ⋯ + e_k*) ∈ M` be the exponent of the boundary
monomial, and let `θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` be the logarithmic form of a basis
`m₁, …, mₙ` of `M`. Then the rational top form `χ^ψ θ` on `X_σ` has order `0` along every prime
divisor `Γ` of `X_σ`. Indeed `ord_Γ(χ^ψ θ) = v_Γ(χ^ψ) + ord_Γ(θ)`; along a toric divisor `D_ρ`
this is `⟨ψ, v_ρ⟩ - 1 = 1 - 1`, and along any other prime divisor both terms vanish.

## Main results

* `PointedCone.IsWeaklySemistable.ordForm_toPluriForms_smul_logForm`: for a weakly semistable
  cone `(σ, φ)`, a basis `b` of `M` and `ψ ∈ M` corresponding to `boundaryMonomialExponent φ`,
  the order of `χ^ψ • logForm k K b` along every prime divisor of `X_σ` is `0`.

## Implementation notes

The setting is that of `PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm`: the
coefficient field `ℂ` is an arbitrary field `k`, `ℝ` is a linearly ordered field `𝕜`, and the
lattice is encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank, `k`
and `M` lying in one universe. A weakly semistable cone is in particular a cone, so `σ` is assumed
rational polyhedral and salient; these conditions are not part of
`PointedCone.IsWeaklySemistable`.

The function field `K = k(X_σ)` is identified with `k(M)` through a ring homomorphism
`ε : k[M] → K` extending the canonical map on `k[P_σ] = Γ(X_σ, 𝒪)`; both `θ` and the character
`χ^ψ = ε (AddMonoidAlgebra.of' k M ψ)` are formed in `K` through `ε`. The boundary monomial
exponent `boundaryMonomialExponent φ` is a functional on `N`, and `ψ : M` is any lattice point
whose functional `p ψ` is it.

The order is `Mori.PrimeDivisor.ordForm` of the rational `1`-canonical form
`(χ^ψ • θ).toPluriForms`; integrality and local Noetherianity of `X_σ` are instance arguments.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

open TensorProduct AlgebraicGeometry CategoryTheory

public section

namespace MMP

universe u

private theorem toPluriForms_smul_aux {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) {n : ℕ} (c : X.functionField) (θ : Mori.RationalTopForms sX n) :
    Mori.RationalTopForms.toPluriForms sX (c • θ) =
      c • Mori.RationalTopForms.toPluriForms sX θ := by
  letI := Mori.functionFieldAlgebra sX
  have h := Mori.tprod_const_smul (K := X.functionField) (n := 1) c
    (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])
  rw [pow_one] at h
  exact h

/-- The order of `f • τ` along a prime divisor is `v_Γ(f) + ord_Γ(τ)`, unless the top forms of the
local ring have no generator, in which case all orders are `0`. -/
private theorem ordForm_smul_aux {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of k)} (Γ : Mori.PrimeDivisor X) {d : ℕ} {m : ℤ}
    {f : X.functionField} (hf : f ≠ 0) (τ : Mori.RationalPluriForms sX d m) :
    Γ.ordForm (f • τ) = X.ord f Γ.genericPoint + Γ.ordForm τ ∨
      (Γ.ordForm τ = 0 ∧ Γ.ordForm (f • τ) = 0) := by
  classical
  letI := Mori.stalkAlgebra sX Γ.genericPoint
  letI := Mori.functionFieldAlgebra sX
  haveI := Mori.isScalarTower_stalk_functionField sX Γ.genericPoint
  by_cases hτ : τ = 0
  · right
    subst hτ
    rw [smul_zero]
    simp
  by_cases h : ∃ σ : ⋀[Γ.localRing]^d Ω[Γ.localRing⁄k], Submodule.span Γ.localRing {σ} = ⊤ ∧
      Mori.topFormsMap k Γ.localRing X.functionField d σ ≠ 0
  · left
    exact Mori.ordAt_smul (k := k) Γ.ord_mul_of_ne_zero
      (fun _ ha => Γ.ord_algebraMap_of_isUnit ha) h hf hτ
  · right
    constructor <;> simp [Mori.PrimeDivisor.ordForm, Mori.ordAt, h]

section CharacterOrder

variable {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
  {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

local notation "Xσ" => affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
local notation "Rσ" => supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))

open scoped Classical in
open Opposite in
set_option maxHeartbeats 1600000 in
/-- The order of the character `χ^ψ` along a prime divisor of `X_σ` is `1` along a toric divisor
and `0` along any other prime divisor, if `⟨ψ, v_ρ⟩ = 1` for every ray. -/
private theorem ord_character_eq_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ)
    [IsIntegral Xσ] [IsLocallyNoetherian Xσ]
    (ε : AddMonoidAlgebra k M →+* (Xσ).functionField)
    (hε : ∀ a : Rσ, ε (a : AddMonoidAlgebra k M) =
        (Xσ).presheaf.germ ⊤ (genericPoint Xσ) trivial
          ((Scheme.ΓSpecIso (.of Rσ)).inv a))
    (Γ : Mori.PrimeDivisor Xσ) :
    Scheme.ord (ε (AddMonoidAlgebra.of' k M ψ)) Γ.genericPoint =
      if ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
          Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
        then 1 else 0 := by
  classical
  haveI hMfree : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI hMtf : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain Rσ := isDomain_supportedSubalgebra _
  haveI hnormal : IsNormal Xσ :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs ψ
  have hmem : ∀ m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)),
      (AddMonoidAlgebra.single m (1 : k)) ∈ supportedSubalgebra k
        (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
    intro m hm
    show _ ∈ AddMonoidAlgebra.supported k k
      ((toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) : AddSubmonoid M) : Set M)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨m, hm, rfl⟩
  let A : Rσ := ⟨AddMonoidAlgebra.single a (1 : k), hmem a ha⟩
  let B : Rσ := ⟨AddMonoidAlgebra.single b (1 : k), hmem b hb⟩
  have hunit : ∀ m : M, IsUnit (AddMonoidAlgebra.single m (1 : k)) := fun m =>
    isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-m) 1, by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def]⟩
  have hB0 : B ≠ 0 := fun h0 =>
    (hunit b).ne_zero (congrArg (fun x : Rσ => (x : AddMonoidAlgebra k M)) h0)
  have hAB : (A : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M ψ * B := by
    show AddMonoidAlgebra.single a (1 : k) =
      AddMonoidAlgebra.of' k M ψ * AddMonoidAlgebra.single b (1 : k)
    have e : ψ + b = a := by rw [← hab]; abel
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one, e]
  have hsφ : ∀ s : Rσ, Mori.rationalFunctionsPresheafTopEquiv Xσ
      (((Mori.toRationalFunctionsPresheaf Xσ).app (op ⊤)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom s)) =
      (Mori.rationalFunctionsEquivFunctionField Xσ).symm (ε (s : AddMonoidAlgebra k M)) := by
    intro s
    rw [hε s]
    funext Z
    exact (Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
      (X := Xσ) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom s) trivial Z trivial).symm
  set χ : (Xσ).functionField := ε (AddMonoidAlgebra.of' k M ψ) with hχdef
  have hχ0 : χ ≠ 0 := by
    have : IsUnit (AddMonoidAlgebra.of' k M ψ) := by
      rw [AddMonoidAlgebra.of'_apply]; exact hunit ψ
    exact (this.map ε).ne_zero
  have hχA : χ * ε (B : AddMonoidAlgebra k M) = ε (A : AddMonoidAlgebra k M) := by
    rw [hχdef, ← map_mul, hAB]
  have hu : IsUnit ((Mori.rationalFunctionsEquivFunctionField Xσ).symm χ) :=
    (isUnit_iff_ne_zero.2 hχ0).map _
  have hφ : (hu.unit : Mori.RationalFunctions Xσ) *
      Mori.rationalFunctionsPresheafTopEquiv _
        (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom B)) =
      Mori.rationalFunctionsPresheafTopEquiv _
        (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom A)) := by
    rw [hsφ B, hsφ A, hu.unit_spec, ← map_mul, hχA]
  have key := PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character p hσ hσs ψ A B
    hB0 hAB hu.unit hφ Γ
  have hord : Γ.ord hu.unit = Scheme.ord χ Γ.genericPoint := by
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Γ
      hu.unit]
    congr 1
    rw [IsUnit.unit_spec, RingEquiv.apply_symm_apply]
  rw [← hord, ← Mori.coeff_principalDivisor, key]
  by_cases h : ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
  · rw [if_pos h]
    obtain ⟨ρ, hρ, hE⟩ := h
    obtain ⟨v, ⟨hv, hρv⟩, -⟩ := hρ.existsUnique_primitive_generator hσ hσs
    have huniq : ∀ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N),
        (PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))) →
        ρ' = ρ ∧ v' = v := by
      rintro ρ' v' ⟨hρ', hv', hρv', hE'⟩
      have hρρ' : ρ' = ρ := by
        by_contra hne
        exact (PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor k hσ p hρ' hρ hne)
          (hE'.symm.trans hE)
      subst hρρ'
      exact ⟨rfl, (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs
        hρ').unique ⟨hv', hρv'⟩ ⟨hv, hρv⟩⟩
    have hsum : (∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N)
        (_ : PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
        p ψ v') = p ψ v := by
      rw [finsum_eq_single _ ρ]
      · rw [finsum_eq_single _ v]
        · rw [finsum_eq_dif, dif_pos ⟨hρ, hv, hρv, hE⟩]
        · intro v' hv'
          rw [finsum_eq_dif, dif_neg]
          exact fun hc => hv' (huniq ρ v' hc).2
      · intro ρ' hρ'
        refine finsum_eq_zero_of_forall_eq_zero fun v' => ?_
        rw [finsum_eq_dif, dif_neg]
        exact fun hc => hρ' (huniq ρ' v' hc).1
    rw [hsum, hψ]
    exact hws.boundaryMonomialExponent_apply_eq_one hρ hv hρv
  · rw [if_neg h]
    refine finsum_eq_zero_of_forall_eq_zero fun ρ' =>
      finsum_eq_zero_of_forall_eq_zero fun v' => ?_
    rw [finsum_eq_dif, dif_neg]
    exact fun hc => h ⟨ρ', hc.1, hc.2.2.2⟩

end CharacterOrder

/-- **The canonical divisor of a weakly semistable toric variety is principal.** Let `(σ, φ)` be
a weakly semistable cone with `σ ⊆ 𝕜 ⊗[ℤ] N` salient and rational polyhedral, let `ψ ∈ M`
correspond to the boundary monomial exponent `boundaryMonomialExponent φ`, let `b` be a basis of
`M`, and let `ε : k[M] → K` identify `k[M]` with a subring of the function field `K` of `X_σ`,
extending the canonical map on `k[P_σ]`. Then the rational top form `χ^ψ θ_b`, with
`θ_b = logForm k K b`, has order `0` along every prime divisor `Γ` of `X_σ`. -/
@[mmp "lem_tsr_ws_canonical_toric"]
public theorem PointedCone.IsWeaklySemistable.ordForm_toPluriForms_smul_logForm
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N ι : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ)
    [IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (ε : AddMonoidAlgebra k M →+*
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hε : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      ε (a : AddMonoidAlgebra k M) =
        (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    (Γ : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    letI sX : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := ε.toAlgebra
    Mori.PrimeDivisor.ordForm Γ
        (Mori.RationalTopForms.toPluriForms sX
          (ε (AddMonoidAlgebra.of' k M ψ) •
            logForm k (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) =
      0 := by
  classical
  have hord := ord_character_eq_aux hws hσ hσs hψ ε hε Γ
  letI sX : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
  letI := Mori.functionFieldAlgebra sX
  letI := ε.toAlgebra
  have hθ : Mori.PrimeDivisor.ordForm Γ (Mori.RationalTopForms.toPluriForms sX (logForm k
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) =
      if ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
          Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
        then -1 else 0 :=
    PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm p hσ hσs ε hε b Γ
  have hunit : IsUnit (AddMonoidAlgebra.of' k M ψ) := by
    rw [AddMonoidAlgebra.of'_apply]
    exact isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-ψ) 1, by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def]⟩
  have hχ0 : ε (AddMonoidAlgebra.of' k M ψ) ≠ 0 := (hunit.map ε).ne_zero
  have e := toPluriForms_smul_aux sX (ε (AddMonoidAlgebra.of' k M ψ))
    (logForm k (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
      Mori.RationalTopForms sX n)
  refine Eq.trans (congrArg (Mori.PrimeDivisor.ordForm Γ) e) ?_
  rcases ordForm_smul_aux Γ hχ0
    (Mori.RationalTopForms.toPluriForms sX (logForm k
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) with h | ⟨h1, h2⟩
  · by_cases hr : ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
    · rw [if_pos hr] at hord hθ
      rw [h, hord, hθ]
      norm_num
    · rw [if_neg hr] at hord hθ
      rw [h, hord, hθ]
      norm_num
  · exact h2

end MMP

end
