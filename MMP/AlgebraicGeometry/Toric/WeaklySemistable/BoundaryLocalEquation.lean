module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponent
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Toric.CharacterDivisor
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.Analysis.Convex.Fan.WeaklySemistable.BoundaryMonomialExponentRay
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Local equations of the boundary of a weakly semistable morphism

Let `f : X → B` be a morphism from a normal Noetherian integral scheme and `Z ⊆ B` a closed subset,
for instance `Z = Supp D_B` for an snc pair `(B, D_B)` over which `f` is weakly semistable. Let
`N` be a lattice with dual `M`, let `(σ, φ)` be a weakly semistable cone, with `σ ⊆ ℝ ⊗ N` and
`φ : N → ℤ^n`, and let `ψ = φ^*(e_1^* + ⋯ + e_n^*) ∈ M` be its boundary monomial exponent. Let
`X_σ` be the affine toric variety of `σ` over a field `k`, with coordinate ring `k[P_σ]` for `P_σ`
the monoid of lattice points of the dual cone, and let `χ^ψ` be the character of `ψ`. Let `W` be a
normal integral scheme with étale morphisms `g : W → X` and `c : W → X_σ`, let `U ⊆ X` be an
open set containing `g(W)`, and let `h ∈ 𝒪_X(U)` with `V(h) = f⁻¹(Z) ∩ U` and `u ∈ 𝒪(W)^×` with
`g^*h = u · c^*χ^ψ`. Then `h` is a local equation of the divisorial part `f⁻¹(Z)_red` along
`g(W)`: for every prime divisor `Γ` of `X` meeting `g(W)`, the coefficient of `Γ` in
`f⁻¹(Z)_red` is `ord_Γ(h)`.

With `ζ ∈ W` over the generic point of `Γ` and `Γ''` the prime divisor of `X_σ` with generic point
`c(ζ)`, étale pull-backs preserve orders, so
`ord_Γ(h) = ord_ζ(g^*h) = ord_ζ(c^*χ^ψ) = ord_{Γ''}(χ^ψ)`. Since `⟨ψ, v_ρ⟩ = 1` for the primitive
generator `v_ρ` of every ray `ρ` of `σ`, this is `1` if `Γ''` is a toric divisor, i.e. lies in
`∂X_σ = V(χ^ψ)`, and `0` otherwise; and `Γ''` lies in `V(χ^ψ)` exactly when `Γ` lies in
`V(h) = f⁻¹(Z) ∩ U`, which is exactly when `Γ` is a component of `f⁻¹(Z)`.

## Main results

* `PointedCone.IsWeaklySemistable.coeff_preimageDivisor_eq_ord`: the coefficient of a prime divisor
  `Γ` meeting `g(W)` in `Mori.preimageDivisor f Z` is the order of `h` along `Γ`.

## Implementation notes

* Weak semistability of `f` and the snc condition on `(B, D_B)` are not hypotheses: the argument
  uses only that `X` is a normal integral scheme, Noetherian so that `f⁻¹(Z)` has finitely many
  components, and that `V(h) = f⁻¹(Z) ∩ U` with `h` nonzero. Accordingly `Supp D_B` is replaced by
  an arbitrary closed subset `Z ⊆ B`.
* The cone `σ ⊆ 𝕜 ⊗[ℤ] N` is over a linearly ordered field `𝕜`, with the lattices encoded by a
  perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`; the case of [AK00] is `𝕜 = ℝ` and `p` the evaluation
  pairing on `M = Module.Dual ℤ N`, with `ψ = boundaryMonomialExponent φ`. The character lattice
  `M` lies in `Type`, so that `X_σ` lies in the universe of `X` and `W`.
* "Strictly convex rational polyhedral" is part of the notion of a cone in [AK00] and is recorded
  by the hypotheses `PointedCone.IsRationalPolyhedral σ` and salience.
* The character `χ^ψ` is given as an element `χ` of `k[P_σ]` whose image in `k[M]` is the
  monomial `single ψ 1`, and it is pulled back to `W` through `Γ(X_σ, ⊤) ≅ k[P_σ]`. The equation
  `g^*h = u · c^*χ^ψ` is stated in `Γ(W, g⁻¹ U)`, the right side restricted from `Γ(W, ⊤)`.
* `V(h) = f⁻¹(Z) ∩ U` is stated through the complement `D(h) = U \ f⁻¹(Z)` of `V(h)` in `U`.
* `ord_Γ(h)` is Mathlib's `AlgebraicGeometry.Scheme.ord` of the image of `h` in the function
  field, at the generic point of `Γ`; forming that image needs `U` nonempty, which holds since
  `Γ` meets `g(W) ⊆ U`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry TensorProduct TopologicalSpace

universe u

public section

namespace MMP

open MMP.Mori

section ToricAux

variable {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

local notation "Xσ" => affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
local notation "Rσ" => supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))

private theorem isAddTorsionFree_of_perfPair_bl (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    IsAddTorsionFree M := by
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- The affine toric variety of a salient rational polyhedral cone is integral, locally
Noetherian and normal. -/
private theorem toric_instances_bl (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ∧
      IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ∧
      IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
  classical
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_perfPair_bl p
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  set P := toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) with hP
  haveI : IsDomain (supportedSubalgebra k P) := isDomain_supportedSubalgebra _
  have hfg : P.FG := fg_toricMonoid p hσ
  haveI : Algebra.FiniteType k (supportedSubalgebra k P) := by
    obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
      obtain ⟨m, hmG, rfl⟩ := hf
      have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
      rw [AddMonoidAlgebra.of'_apply]
      show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
      rw [AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨m, hmP, rfl⟩
    · intro f hf
      have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
      rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
      have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
          (Algebra.adjoin k (↑(hGfin.toFinset.image
            (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rw [← hG] at hm
        induction hm using AddSubmonoid.closure_induction with
        | mem x hx =>
          refine Algebra.subset_adjoin ?_
          simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
          exact ⟨x, hx, rfl⟩
        | zero =>
          have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
          exact Subalgebra.one_mem _
        | add x y hx hy ihx ihy =>
          have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
          rw [this]
          exact Subalgebra.mul_mem _ ihx ihy
      exact hle hf'
  haveI : IsNoetherianRing (supportedSubalgebra k P) :=
    Algebra.FiniteType.isNoetherianRing k (supportedSubalgebra k P)
  exact ⟨inferInstance, inferInstance,
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs⟩

/-- The rational function `χ^ψ` on `X_σ` is nonzero. -/
private theorem germ_character_ne_zero [IsIntegral Xσ] {ψ : M} (χ : Rσ)
    (hχ : (χ : AddMonoidAlgebra k M) = AddMonoidAlgebra.single ψ 1) :
    (Xσ).germToFunctionField ⊤ ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv χ) ≠ 0 := by
  have hχ0 : χ ≠ 0 := by
    intro h0
    have := congrArg (fun x : Rσ => (x : AddMonoidAlgebra k M)) h0
    simp [hχ] at this
  intro h0
  apply hχ0
  refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv).1 ?_
  rw [map_zero]
  exact (Scheme.germToFunctionField_injective Xσ ⊤) (h0.trans (map_zero _).symm)

/-- The sum over the rays whose toric divisor is `E` of the pairing of the boundary monomial
exponent with the primitive generator is at most one: there is at most one such ray, and the
pairing with it is one. -/
private theorem finsum_pairing_le_one [Module.Finite ℤ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ) (E : Mori.PrimeDivisor Xσ) :
    (∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
        (_ : PointedCone.IsRayOf p ρ σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
          ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
        p ψ v) ≤ 1 := by
  classical
  by_cases h : ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf p ρ σ ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
        E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))
  · obtain ⟨ρ, v, hρ, hv, hρv, hE⟩ := h
    have huniq : ∀ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N),
        (PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))) →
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
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
        p ψ v') = p ψ v := by
      rw [finsum_eq_single _ ρ]
      · rw [finsum_eq_single _ v]
        · rw [finsum_eq_dif, dif_pos ⟨hρ, hv, hρv, hE⟩]
        · intro v' hv'
          rw [finsum_eq_dif, dif_neg]
          intro hc
          exact hv' (huniq ρ v' hc).2
      · intro ρ' hρ'
        apply finsum_eq_zero_of_forall_eq_zero
        intro v'
        rw [finsum_eq_dif, dif_neg]
        intro hc
        exact hρ' (huniq ρ' v' hc).1
    rw [hsum, hψ]
    exact (hws.boundaryMonomialExponent_apply_eq_one hρ hv hρv).le
  · have hz : (∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N)
        (_ : PointedCone.IsRayOf p ρ' σ ∧
          TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ' : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v') ∧
          ρ' = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v'} ∧
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
        p ψ v') = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro ρ'
      apply finsum_eq_zero_of_forall_eq_zero
      intro v'
      rw [finsum_eq_dif, dif_neg]
      intro hc
      exact h ⟨ρ', v', hc⟩
    rw [hz]
    exact zero_le_one

open Opposite in
set_option maxHeartbeats 1600000 in
/-- The character `χ^ψ` of the boundary monomial has order at most one along every prime divisor of
`X_σ`. -/
private theorem ord_character_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ)
    [hI : IsIntegral Xσ] [IsLocallyNoetherian Xσ] [IsNormal Xσ]
    (χ : Rσ) (hχ : (χ : AddMonoidAlgebra k M) = AddMonoidAlgebra.single ψ 1)
    (E : Mori.PrimeDivisor Xσ) :
    Scheme.ord (((Xσ).presheaf.germ ⊤ (genericPoint Xσ) trivial).hom
        ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv χ)) E.genericPoint ≤ 1 := by
  classical
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_perfPair_bl p
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set a : Γ(Xσ, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv χ with ha
  set Φ : RationalFunctions Xσ := rationalFunctionsPresheafTopEquiv Xσ
    (((toRationalFunctionsPresheaf Xσ).app (op ⊤)).hom a) with hΦ
  have hΦ' : Φ = (rationalFunctionsEquivFunctionField Xσ).symm
      (((Xσ).presheaf.germ ⊤ (genericPoint Xσ) trivial).hom a) := by
    funext Z
    exact (Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
      (X := Xσ) ⊤ a trivial Z trivial).symm
  have hχ0 : χ ≠ 0 := by
    intro h0
    have := congrArg (fun x : Rσ => (x : AddMonoidAlgebra k M)) h0
    simp [hχ] at this
  have ha0 : a ≠ 0 := by
    intro h0
    apply hχ0
    refine (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv).1 ?_
    rw [map_zero]
    exact h0
  have hFF : ((Xσ).presheaf.germ ⊤ (genericPoint Xσ) trivial).hom a ≠ 0 := by
    intro h0
    apply ha0
    exact (Scheme.germToFunctionField_injective Xσ ⊤) (h0.trans (map_zero _).symm)
  have hu : IsUnit Φ := by
    rw [hΦ']
    exact (isUnit_iff_ne_zero.2 hFF).map _
  have hφ : (hu.unit : RationalFunctions Xσ) *
      rationalFunctionsPresheafTopEquiv _ (((toRationalFunctionsPresheaf _).app (op ⊤)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom (1 : Rσ))) =
      rationalFunctionsPresheafTopEquiv _ (((toRationalFunctionsPresheaf _).app (op ⊤)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom χ)) := by
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of Rσ)).inv.hom (1 : Rσ) = 1 := map_one _
    have h2 : ((toRationalFunctionsPresheaf Xσ).app (op ⊤)).hom (1 : Γ(Xσ, ⊤)) = 1 := map_one _
    have h3 : rationalFunctionsPresheafTopEquiv Xσ 1 = 1 := map_one _
    rw [h1, h2, h3]
    exact (mul_one _).trans hu.unit_spec
  have h10 : (1 : Rσ) ≠ 0 := by
    intro h
    have := congrArg (fun x : Rσ => (x : AddMonoidAlgebra k M)) h
    simp at this
  have key := PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character p hσ hσs ψ χ 1
    h10 (by rw [hχ]; simp [AddMonoidAlgebra.of'_apply]) hu.unit hφ E
  have hord : E.ord hu.unit =
      Scheme.ord (((Xσ).presheaf.germ ⊤ (genericPoint Xσ) trivial).hom a) E.genericPoint := by
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' E
      hu.unit]
    congr 1
    rw [IsUnit.unit_spec, hΦ', RingEquiv.apply_symm_apply]
  rw [← hord, ← Mori.coeff_principalDivisor, key]
  exact finsum_pairing_le_one hws hσ hσs hψ E

end ToricAux

section EtaleAux

open IsLocalRing in
/-- Along a local homomorphism of discrete valuation rings with `𝔪_R R' = 𝔪_{R'}`, the order of
vanishing is preserved: a uniformizer maps to a uniformizer. -/
private theorem ordFrac_map_eq_bl {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') (hφ : (maximalIdeal R).map φ = maximalIdeal R') (ψ : K →+* K')
    (hψ : ∀ a, ψ (algebraMap R K a) = algebraMap R' K' (φ a)) (x : K) :
    Ring.ordFrac R' (ψ x) = Ring.ordFrac R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  have key : ∀ a : R, a ≠ 0 → Ring.ordFrac R' (algebraMap R' K' (φ a)) =
      Ring.ordFrac R (algebraMap R K a) := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible hϖ',
      Ring.ordFrac_of_isUnit (u.isUnit), Ring.ordFrac_of_isUnit (u.isUnit.map φ)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · simp [ha]
  rw [map_div₀, map_div₀, map_div₀, hψ, hψ, key a ha, key b (nonZeroDivisors.ne_zero hb)]

/-- The local ring at a point of codimension one of a normal locally Noetherian integral scheme is
a discrete valuation ring. -/
private theorem isDiscreteValuationRing_stalk_of_coheight_bl {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {z : X} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have h5 : IsNoetherianRing (X.presheaf.stalk z) ∧ IsLocalRing (X.presheaf.stalk z) ∧
      IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk z) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal z, by
      rw [ringKrullDim_stalk_eq_coheight, hz]; rfl⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae (X.presheaf.stalk z)).out 5 1).mp h5
  exact h

/-- Orders of rational functions are preserved by an étale morphism at a point of codimension
one: `v_y(f^* g) = v_{f y}(g)`. -/
private theorem ord_functionFieldMap_of_etale_bl {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [Etale f] [IsDominant f] {y : Y} (hy : Order.coheight y = 1)
    (hfy : Order.coheight (f y) = 1) (g : X.functionField) :
    Y.ord (functionFieldMap f g) y = X.ord g (f y) := by
  by_cases hg : g = 0
  · simp [hg]
  have := isDiscreteValuationRing_stalk_of_coheight_bl hy
  have := isDiscreteValuationRing_stalk_of_coheight_bl hfy
  have h := ordFrac_map_eq_bl (K := X.functionField) (K' := Y.functionField) (f.stalkMap y).hom
    (MMP.Etale.stalkMap_structure f y).2.2.1 (functionFieldMap f)
    (functionFieldMap_algebraMap_stalk f y) g
  rw [Scheme.ord_eq_iff hy ((map_ne_zero _).mpr hg), Scheme.ordHom]
  have h2 := (Scheme.ord_eq_iff hfy hg (n := X.ord g (f y))).mp rfl
  rw [Scheme.ordHom] at h2
  exact h.trans h2

/-- Étale morphisms preserve the coheight of points. -/
private theorem coheight_eq_of_etale_bl {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    [IsLocallyNoetherian X] (w : W) :
    Order.coheight w = Order.coheight (g w) := by
  have h := (MMP.Etale.stalkMap_structure g w).2.2.2.2.2
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

/-- An étale morphism between integral schemes is dominant. -/
private theorem isDominant_of_etale_bl {W X : Scheme.{u}} [IsIntegral X] [IsIntegral W]
    (g : W ⟶ X) [Etale g] : IsDominant g := by
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  refine ⟨?_⟩
  exact (Scheme.Hom.isOpenMap g).isOpen_range.dense (Set.range_nonempty g)

/-- The pull-back of function fields sends the function `s ∈ Γ(X, V)` to `φ^♯ s`. -/
private theorem functionFieldMap_germToFunctionField_bl {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (φ : Y ⟶ X) [IsDominant φ] {V : X.Opens} {η : Y} (hη : φ η ∈ V)
    [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)] (s : Γ(X, V)) :
    functionFieldMap φ (X.germToFunctionField V s) =
      Y.germToFunctionField (φ ⁻¹ᵁ V) (φ.app V s) := by
  have hη' : η ∈ φ ⁻¹ᵁ V := hη
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := V) (x := φ η) hη s,
    MMP.Mori.functionFieldMap_algebraMap_stalk φ η, Scheme.Hom.germ_stalkMap_apply φ V η hη,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := φ ⁻¹ᵁ V) (x := η) hη']

/-- Restriction of sections does not change the associated rational function. -/
private theorem germToFunctionField_res_bl {X : Scheme.{u}} [IsIntegral X] {V T : X.Opens}
    [Nonempty V] [Nonempty T] (hVT : V ≤ T) (s : Γ(X, T)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE hVT).op s) = X.germToFunctionField T s := by
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty V›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
    ← Scheme.algebraMap_germ_eq_germToFunctionField X (hVT hx)]
  congr 1
  exact X.presheaf.germ_res_apply (homOfLE hVT) x hx s

/-- A non-unit of the local ring at a point of codimension one has order at least one. -/
private theorem one_le_ord_of_not_isUnit_bl {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {x : X} (hx : Order.coheight x = 1)
    {a : X.presheaf.stalk x} (ha : a ≠ 0) (hau : ¬ IsUnit a) :
    1 ≤ X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x := by
  haveI := isDiscreteValuationRing_stalk_of_coheight_bl hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hau (by simpa using u.isUnit)
  have hne : algebraMap (X.presheaf.stalk x) X.functionField (↑u * ϖ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)).2 ha
  rw [Scheme.le_ord_iff hx hne, Scheme.ordHom]
  simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_of_isUnit u.isUnit,
    one_mul]
  show WithZero.exp (1 : ℤ) ≤ _
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp]
  have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  simpa using this

end EtaleAux

section Components

/-- The coefficient of a prime divisor in the divisorial part of `f⁻¹(Z)` is `1` if its support is
an irreducible component of `f⁻¹(Z)` and `0` otherwise. -/
private theorem coeff_preimageDivisor_eq_ite_bl {X B : Scheme.{u}} [NoetherianSpace X]
    (f : X ⟶ B) (Z : Closeds B) (E : Mori.PrimeDivisor X) :
    (Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support →
        (preimageDivisor f Z).coeff E = 1) ∧
      (¬ Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support →
        (preimageDivisor f Z).coeff E = 0) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · have hE' : Pr E := hE
    simp [hfin.mem_toFinset, hE']
  · have hE' : ¬ Pr E := hE
    simp [hfin.mem_toFinset, hE']

/-- Let `h` be a nonzero rational function, regular on `U`, whose non-vanishing locus in `U` is the
complement of `f⁻¹(Z)`. A prime divisor with generic point in `U` is an irreducible component of
`f⁻¹(Z)` exactly when its generic point lies in `f⁻¹(Z)`. -/
private theorem maximal_support_iff_bl {X B : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ B) (Z : Closeds B) {U : X.Opens} [Nonempty U] (h : Γ(X, U))
    (hh : (X.basicOpen h : Set X) = (U : Set X) \ f.base ⁻¹' (Z : Set B))
    (hξ : X.germToFunctionField U h ≠ 0) (Γ : Mori.PrimeDivisor X)
    (hηU : Γ.genericPoint ∈ U) :
    Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) Γ.support ↔
      Γ.genericPoint ∈ f.base ⁻¹' (Z : Set B) := by
  have hZc : IsClosed (f.base ⁻¹' (Z : Set B)) := Z.isClosed.preimage f.continuous
  have hsupp : Γ.support = closure {Γ.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure Γ
  constructor
  · intro hmax
    exact hmax.1.2 (hsupp ▸ subset_closure rfl)
  · intro hη
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hsupp]; exact isIrreducible_singleton.closure
    · rw [hsupp]; exact closure_minimal (Set.singleton_subset_iff.2 hη) hZc
    · rintro T ⟨hTirr, hTZ⟩ hsT
      have ht : IsGenericPoint hTirr.genericPoint (closure T) :=
        hTirr.isGenericPoint_genericPoint_closure
      set t := hTirr.genericPoint with htdef
      have hηT : Γ.genericPoint ∈ T := hsT (hsupp ▸ subset_closure rfl)
      have hts : t ⤳ Γ.genericPoint :=
        specializes_iff_mem_closure.2 (by rw [ht.def]; exact subset_closure hηT)
      have htU : t ∈ U := hts.mem_open U.isOpen hηU
      have htZ : t ∈ f.base ⁻¹' (Z : Set B) :=
        (closure_minimal hTZ hZc) (by rw [← ht.def]; exact subset_closure rfl)
      have htb : t ∉ X.basicOpen h := by
        intro hb
        have : t ∈ (X.basicOpen h : Set X) := hb
        rw [hh] at this
        exact this.2 htZ
      by_cases hteq : t = Γ.genericPoint
      · rw [hsupp]
        intro x hx
        have : x ∈ closure {t} := by rw [ht.def]; exact subset_closure hx
        rwa [hteq] at this
      · exfalso
        have hlt : Γ.genericPoint < t :=
          lt_iff_le_not_ge.2 ⟨Scheme.le_iff_specializes.mpr hts, fun hge =>
            hteq ((Scheme.le_iff_specializes.mp hge).antisymm hts).symm.eq⟩
        have h1 := Order.coheight_add_one_le hlt
        rw [Γ.coheight_genericPoint] at h1
        have hgt : t = genericPoint X := by
          by_contra hne
          have hgs : genericPoint X ⤳ t := (genericPoint_spec X).specializes (Set.mem_univ t)
          have hlt2 : t < genericPoint X :=
            lt_iff_le_not_ge.2 ⟨Scheme.le_iff_specializes.mpr hgs, fun hge =>
              hne ((Scheme.le_iff_specializes.mp hge).antisymm hgs).eq⟩
          have h2 := Order.coheight_add_one_le hlt2
          have h3 : Order.coheight (genericPoint X) + 1 + 1 ≤ 1 :=
            le_trans (by gcongr) h1
          have h4 : (2 : ℕ∞) ≤ 1 := calc
            (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
            _ ≤ Order.coheight (genericPoint X) + 1 + 1 := by gcongr; exact zero_le
            _ ≤ 1 := h3
          exact absurd h4 (by norm_num)
        apply htb
        rw [hgt]
        have hgU : genericPoint X ∈ U := by
          obtain ⟨⟨v, hv⟩⟩ := ‹Nonempty U›
          exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨v, Set.mem_univ _, hv⟩
        exact (Scheme.mem_basicOpen X h (genericPoint X) hgU).2 (isUnit_iff_ne_zero.2 hξ)

/-- A unit of the local ring at a point of codimension one has order zero. -/
private theorem ord_eq_zero_of_isUnit_bl {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {x : X} (hx : Order.coheight x = 1)
    {a : X.presheaf.stalk x} (ha : IsUnit a) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 := by
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hne : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)).2
      ha.ne_zero
  rw [Scheme.ord_eq_iff hx hne, Scheme.ordHom]
  exact Ring.ordFrac_of_isUnit ha

end Components

section Main

/-- **Local equations of the boundary**, for an arbitrary étale chart `c : W ⟶ Y` and a function
`a₀ ∈ Γ(Y, ⊤)` whose order along every prime divisor of `Y` is at most one. -/
private theorem coeff_preimageDivisor_eq_ord_generic {X B W Y : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] [IsNormal X] [IsIntegral W] [IsNormal W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ B) (Z : Closeds B) (g : W ⟶ X) [Etale g]
    (c : W ⟶ Y) [Etale c] (U : X.Opens) [Nonempty U] (hgU : Set.range g.base ⊆ U) (h : Γ(X, U))
    (hh : (X.basicOpen h : Set X) = (U : Set X) \ f.base ⁻¹' (Z : Set B))
    (u : Γ(W, ⊤)ˣ) (a₀ : Γ(Y, ⊤)) (ha₀ : Y.germToFunctionField ⊤ a₀ ≠ 0)
    (hbd : ∀ E : Mori.PrimeDivisor Y, Y.ord (Y.germToFunctionField ⊤ a₀) E.genericPoint ≤ 1)
    (hgh : g.app U h = W.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
      ((u : Γ(W, ⊤)) * c.appTop a₀))
    (Γ : Mori.PrimeDivisor X) (hΓ : ((Γ.support : Set X) ∩ Set.range g.base).Nonempty) :
    (preimageDivisor f Z).coeff Γ =
      X.ord (algebraMap Γ(X, U) X.functionField h) Γ.genericPoint := by
  classical
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : IsDominant g := isDominant_of_etale_bl g
  haveI : IsDominant c := isDominant_of_etale_bl c
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  obtain ⟨x, hxΓ, w, hw⟩ := hΓ
  have hsupp : Γ.support = closure {Γ.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure Γ
  have hηx : Γ.genericPoint ⤳ x := specializes_iff_mem_closure.2 (hsupp ▸ hxΓ)
  have hηg : Γ.genericPoint ∈ Set.range g.base :=
    hηx.mem_open (Scheme.Hom.isOpenMap g).isOpen_range ⟨w, hw⟩
  obtain ⟨ζ, hζ⟩ := hηg
  have hζ' : g ζ = Γ.genericPoint := hζ
  have hηU : Γ.genericPoint ∈ U := hgU ⟨ζ, hζ⟩
  have hη1 : Order.coheight Γ.genericPoint = 1 := Γ.coheight_genericPoint
  have hζ1 : Order.coheight ζ = 1 := by
    rw [coheight_eq_of_etale_bl g ζ, hζ']; exact hη1
  obtain ⟨Γ'', hΓ''⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq c
    (AlgebraicGeometry.PrimeDivisor.ofCoheightOne ζ hζ1)
  have hcζ : Γ''.genericPoint = c ζ := by
    rw [hΓ'']
    exact congrArg c (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne ζ hζ1)
  have hcζ1 : Order.coheight (c ζ) = 1 := hcζ ▸ Γ''.coheight_genericPoint
  haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨ζ, show g ζ ∈ U from hζ' ▸ hηU⟩⟩
  haveI : Nonempty (⊤ : W.Opens) := ⟨⟨ζ, trivial⟩⟩
  haveI : Nonempty (c ⁻¹ᵁ (⊤ : Y.Opens)) := ⟨⟨ζ, trivial⟩⟩
  set ξ : X.functionField := X.germToFunctionField U h with hξdef
  have hkey : functionFieldMap g ξ = W.germToFunctionField ⊤ (↑u * c.appTop a₀) := by
    rw [hξdef, functionFieldMap_germToFunctionField_bl g (η := ζ) (show g ζ ∈ U from hζ' ▸ hηU),
      hgh]
    exact germToFunctionField_res_bl le_top _
  have hgc : W.germToFunctionField ⊤ (c.appTop a₀) =
      functionFieldMap c (Y.germToFunctionField ⊤ a₀) :=
    (functionFieldMap_germToFunctionField_bl c (η := ζ) (V := ⊤) trivial a₀).symm
  have hgc_ne : W.germToFunctionField ⊤ (c.appTop a₀) ≠ 0 := by
    rw [hgc]; exact (map_ne_zero _).2 ha₀
  have hu_ne : W.germToFunctionField ⊤ (u : Γ(W, ⊤)) ≠ 0 := by
    intro h0
    have := (Scheme.germToFunctionField_injective W ⊤) (h0.trans (map_zero _).symm)
    exact u.ne_zero this
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have := hkey
    rw [h0, map_zero, map_mul] at this
    exact mul_ne_zero hu_ne hgc_ne this.symm
  have hord : X.ord ξ Γ.genericPoint ≤ 1 := by
    have e1 : W.ord (functionFieldMap g ξ) ζ = X.ord ξ (g ζ) :=
      ord_functionFieldMap_of_etale_bl g hζ1 (hζ' ▸ hη1) ξ
    rw [hζ'] at e1
    rw [← e1, hkey, map_mul, Scheme.ord_mul hu_ne hgc_ne, Scheme.ord_of_isUnit u.isUnit
      (show ζ ∈ (⊤ : W.Opens) from trivial), zero_add, hgc]
    have e2 : W.ord (functionFieldMap c (Y.germToFunctionField ⊤ a₀)) ζ =
        Y.ord (Y.germToFunctionField ⊤ a₀) (c ζ) :=
      ord_functionFieldMap_of_etale_bl c hζ1 hcζ1 _
    rw [e2, ← hcζ]
    exact hbd Γ''
  have hsub : ξ = algebraMap (X.presheaf.stalk Γ.genericPoint) X.functionField
      (X.presheaf.germ U Γ.genericPoint hηU h) :=
    (Scheme.algebraMap_germ_eq_germToFunctionField X hηU h).symm
  have hbas : Γ.genericPoint ∈ X.basicOpen h ↔
      IsUnit (X.presheaf.germ U Γ.genericPoint hηU h) :=
    Scheme.mem_basicOpen X h _ hηU
  have hmax := maximal_support_iff_bl f Z h hh hξ_ne Γ hηU
  haveI : NoetherianSpace X := inferInstance
  have hcoeff := coeff_preimageDivisor_eq_ite_bl f Z Γ
  change (preimageDivisor f Z).coeff Γ = X.ord ξ Γ.genericPoint
  by_cases hZ : Γ.genericPoint ∈ f.base ⁻¹' (Z : Set B)
  · rw [hcoeff.1 (hmax.2 hZ)]
    have hnu : ¬ IsUnit (X.presheaf.germ U Γ.genericPoint hηU h) := fun hu => by
      have h1 : Γ.genericPoint ∈ (X.basicOpen h : Set X) := hbas.2 hu
      rw [hh] at h1
      exact h1.2 hZ
    have ha : X.presheaf.germ U Γ.genericPoint hηU h ≠ 0 := fun h0 =>
      hξ_ne (by rw [hsub, h0, map_zero])
    have h1 := one_le_ord_of_not_isUnit_bl hη1 ha hnu
    rw [← hsub] at h1
    exact (le_antisymm hord h1).symm
  · have hmx : ¬ Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B))
        Γ.support := fun hm => hZ (hmax.1 hm)
    rw [hcoeff.2 hmx]
    have hb : Γ.genericPoint ∈ X.basicOpen h := by
      have h1 : Γ.genericPoint ∈ (U : Set X) \ f.base ⁻¹' (Z : Set B) := ⟨hηU, hZ⟩
      rw [← hh] at h1
      exact h1
    have h2 := ord_eq_zero_of_isUnit_bl hη1 (hbas.1 hb)
    rw [← hsub] at h2
    exact h2.symm

end Main

/-- **Local equations of the boundary.** Let `(σ, φ)` be a weakly semistable cone, with `σ`
salient and rational polyhedral, and `ψ ∈ M` the boundary monomial exponent of `φ`. Let `X` be a
normal Noetherian integral scheme, `f : X ⟶ B` a morphism, `Z ⊆ B` closed, `W` a normal integral
scheme with étale morphisms `g : W ⟶ X` and `c : W ⟶ X_σ`, `U ⊆ X` open with `g(W) ⊆ U`, and
`h ∈ Γ(X, U)` with `V(h) = f⁻¹(Z) ∩ U`, such that `g^*h = u · c^*χ^ψ` for a unit `u` of `Γ(W, ⊤)`.
Then for every prime divisor `Γ` of `X` meeting `g(W)` the coefficient of `Γ` in `f⁻¹(Z)_red` is
`ord_Γ(h)`. -/
@[mmp "lem_tsr_ws_boundary_local_equation"]
public theorem PointedCone.IsWeaklySemistable.coeff_preimageDivisor_eq_ord
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type} {N ι : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable p σ φ) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {ψ : M}
    (hψ : p ψ = boundaryMonomialExponent φ)
    {X B W : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [IsIntegral W]
    [IsNormal W] (f : X ⟶ B) (Z : Closeds B) (g : W ⟶ X) [Etale g]
    (c : W ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) [Etale c]
    (U : X.Opens) [Nonempty U] (hgU : Set.range g.base ⊆ U) (h : Γ(X, U))
    (hh : (X.basicOpen h : Set X) = (U : Set X) \ f.base ⁻¹' (Z : Set B))
    (u : Γ(W, ⊤)ˣ) (χ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hχ : (χ : AddMonoidAlgebra k M) = AddMonoidAlgebra.single ψ 1)
    (hgh : g.app U h = W.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
      ((u : Γ(W, ⊤)) * c.appTop ((Scheme.ΓSpecIso _).inv χ)))
    (Γ : Mori.PrimeDivisor X) (hΓ : ((Γ.support : Set X) ∩ Set.range g.base).Nonempty) :
    (preimageDivisor f Z).coeff Γ =
      X.ord (algebraMap Γ(X, U) X.functionField h) Γ.genericPoint := by
  classical
  obtain ⟨hI, hL, hN⟩ := toric_instances_bl (k := k) (p := p) hσ hσs
  haveI := hI
  haveI := hL
  haveI := hN
  exact coeff_preimageDivisor_eq_ord_generic f Z g c U hgU h hh u
    ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k
      (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv χ)
    (germ_character_ne_zero χ hχ)
    (fun E => ord_character_le_one hws hσ hσs hψ χ hχ E) hgh Γ hΓ

end MMP

end
