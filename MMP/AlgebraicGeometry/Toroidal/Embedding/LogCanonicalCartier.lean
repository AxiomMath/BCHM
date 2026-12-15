module
public import MMP.AlgebraicGeometry.Toroidal.Embedding.ChartBoundaryCoefficients
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Divisor.EtaleCartierDescent
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormPullbackNeZero
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement
public import MMP.AlgebraicGeometry.Toric.ULiftLattice

/-!
# The log canonical divisor of a toroidal embedding is Cartier

Let `X` be a normal variety of dimension `n` over an algebraically closed field `k`, with structure
morphism `s_X : X ⟶ Spec k`, let `U ⊆ X` be a toroidal embedding with boundary divisor `D_U`, and
let `ω` be a nonzero rational `n`-form on `X`. Then `div(ω) + D_U` is a Cartier divisor.

Near a closed point `x`, the toroidal embedding is étale locally an affine toric variety `X_σ`,
attached to a cone `σ` in `ℝ ⊗ N` for a lattice `N`, with toric boundary `∂X_σ`: there are étale
morphisms `g : W ⟶ X` and `c : W ⟶ X_σ` from a normal variety `W` through `x`, with
`g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. Let `θ` be the logarithmic volume form on `X_σ`, and let `Γ'` be a prime
divisor of `W` whose generic point maps under `g` to the generic point of a prime divisor `Γ` of
`X`, and under `c` to the generic point of a prime divisor `Γ''` of `X_σ`. Since
`ord_{Γ''}(θ) = -coeff_Γ(D_U)`, the unit `ρ = g^*ω / c^*θ` of `k(W)` satisfies
`ord_{Γ'}(ρ) = coeff_Γ(div(ω) + D_U)`. Étale descent of the Cartier property then gives a local
equation of `div(ω) + D_U` near `x`, and every point specializes to a closed point.

## Main results

* `IsToroidalEmbedding.isCartier_divisorOfForm_add_boundaryDivisor`: for a toroidal embedding
  `U ⊆ X` and a nonzero rational `n`-form `ω`, the divisor `div(ω) + D_U` is Cartier.

## Implementation notes

The rational forms `ω` and `θ` have degree `n = dim X`, recorded as `topologicalKrullDim X = n`.
The instance arguments on `X` and on `s_X` (the argument `sX`) are those `Mori.divisorOfForm` and
`Mori.Divisor.IsCartier` need; all of them follow from `X` being a normal variety.

The étale chart `g : W ⟶ X`, `c : W ⟶ X_σ` comes from a toroidal chart of `X → Spec k`, together
with the compatibility `c ≫ s_{X_σ} = g ≫ s_X`, where `s_{X_σ} : X_σ ⟶ Spec k` is the structure
morphism, under which the pull-backs of forms along `g` and `c` can be compared. The dual lattice
of the chart is taken to be `ULift (Hom(N, ℤ))` in the universe of `k`, paired with `N` by
`Module.uliftDualPairing`. The affine toric variety built from `Module.uliftDualPairing` is
isomorphic to the one built from `Hom(N, ℤ)`, and the toric boundary is transported along that
isomorphism of affine toric varieties.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP.IsToroidalEmbedding

open MMP.Mori
open Module (uliftDualPairing)

section ULiftTransport

private lemma pairing_uliftDualPairing (N : Type) [AddCommGroup N] (u : ℝ ⊗[ℤ] N)
    (m : ULift.{u} (Module.Dual ℤ N)) :
    pairingBaseChange ℝ (uliftDualPairing.{u} ℤ N).flip u (1 ⊗ₜ m) =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
        (1 ⊗ₜ m.down) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- An isomorphism `e : M ≃+ M'` carrying the submonoid `S` onto `S'` induces
`k[S] ≃ₐ[k] k[S']`. -/
private noncomputable def transportSupported' (k : Type*) [CommRing k] {M M' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] (e : M ≃+ M') (S : AddSubmonoid M) (S' : AddSubmonoid M')
    (hS : ∀ m, m ∈ S ↔ e m ∈ S') :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.mapDomainAlgHom k k e.toAddMonoidHom).comp
      (supportedSubalgebra k S).val).codRestrict (supportedSubalgebra k S') (fun x =>
        AddMonoidAlgebra.mapDomain_mem_supported (f := e.toAddMonoidHom)
          (fun m hm => (hS m).1 hm) x.2))
    ⟨fun x y hxy => Subtype.ext (AddMonoidAlgebra.mapDomain_injective e.injective
        (congrArg Subtype.val hxy)), fun y => by
      refine ⟨⟨AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom (y : AddMonoidAlgebra k M'),
        AddMonoidAlgebra.mapDomain_mem_supported (f := e.symm.toAddMonoidHom)
          (fun m' hm' => (hS _).2 (by simpa using hm')) y.2⟩, Subtype.ext ?_⟩
      show AddMonoidAlgebra.mapDomain e.toAddMonoidHom
        (AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom _) = _
      apply AddMonoidAlgebra.ext
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain,
        ← Finsupp.mapDomain_comp]
      have : (⇑e.toAddMonoidHom ∘ ⇑e.symm.toAddMonoidHom) = id := by ext; simp
      rw [this, Finsupp.mapDomain_id]⟩

private theorem mem_toricMonoid_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N)) (m : M) :
    m ∈ toricMonoid ℝ p σ ↔
      ∀ u ∈ σ, 0 ≤ pairingBaseChange ℝ p.flip u ((1 : ℝ) ⊗ₜ[ℤ] m) :=
  Iff.rfl

/-- `k[P_σ] ⊆ k[ULift M]` and `k[P_σ] ⊆ k[M]` are isomorphic. -/
private noncomputable def xiRingEquiv (k : Type*) [CommRing k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    supportedSubalgebra k (toricMonoid ℝ (uliftDualPairing.{u} ℤ N) σ) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ) :=
  transportSupported' k (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ N)).toAddEquiv _ _
    (fun m => by
      rw [mem_toricMonoid_iff, mem_toricMonoid_iff]
      refine forall₂_congr fun u _ => ?_
      rw [pairing_uliftDualPairing]
      rfl)

private lemma isIso_xi {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    IsIso (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
    (xiRingEquiv.{u} k σ).toRingEquiv).hom))

private lemma xi_comp_structure {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (uliftDualPairing.{u} ℤ N) σ)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact (xiRingEquiv.{u} k σ).commutes a

/-- The toric boundary for the lattice `ULift (Hom(N, ℤ))` pulls back along `X_σ → X_σ'` to the
toric boundary for the lattice `Hom(N, ℤ)`. -/
private theorem preimage_support_toricBoundary_xi {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) :
    (Spec.map (CommRingCat.ofHom
        (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom))
      ⁻¹' ((toricBoundary k ℝ (uliftDualPairing.{u} ℤ N) σ).support : Set _) =
    ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
      Set _) := by
  rw [← PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support (k := k)
    (uliftDualPairing.{u} ℤ N) hσ hσs,
    ← PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support (k := k)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs]
  set ι := Spec.map (CommRingCat.ofHom
    (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom) with hι
  haveI : IsIso ι := isIso_xi.{u} (k := k) (σ : Set (ℝ ⊗[ℤ] N))
  let e : AddMonoidAlgebra k (ULift.{u} (Module.Dual ℤ N)) ≃ₐ[k]
      AddMonoidAlgebra k (Module.Dual ℤ N) :=
    AddMonoidAlgebra.domCongr k k (ULift.moduleEquiv (R := ℤ)).toAddEquiv
  let θ : Spec (.of (AddMonoidAlgebra k (Module.Dual ℤ N))) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Module.Dual ℤ N)))) :=
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  haveI : IsIso θ :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e.toRingEquiv).hom))
  have hcomm : Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          (σ : Set (ℝ ⊗[ℤ] N)))).val.toRingHom) ≫ ι =
      θ ≫ Spec.map (CommRingCat.ofHom (supportedSubalgebra k
        (toricMonoid ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))).val.toRingHom) := by
    simp only [hι, θ, ← Spec.map_comp]
    congr 1
  have hθb : Function.Bijective θ := ConcreteCategory.bijective_of_isIso θ.base
  have hιb : Function.Bijective ι := ConcreteCategory.bijective_of_isIso ι.base
  ext x
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, not_iff_not]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := hθb.2 s
    refine ⟨t, hιb.1 ?_⟩
    rw [← hs, ← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  · rintro ⟨t, rfl⟩
    refine ⟨θ t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]

end ULiftTransport

section ToricForm

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}

/-- The structure morphism of the affine toric variety of `σ`, for the lattice
`ULift (Hom(N, ℤ))`. -/
private noncomputable abbrev sToric (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) σ ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k
    (supportedSubalgebra k (toricMonoid ℝ (uliftDualPairing.{u} ℤ N) σ))))

/-- The function field of `X_σ` is a `k[M]`-algebra extending `k[P_σ] → k(X_σ)`. -/
private theorem exists_ringHom_functionField_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))] :
    ∃ ε : AddMonoidAlgebra k M →+*
        (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField,
      ∀ f : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))),
        ε (f : AddMonoidAlgebra k M) =
          ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
              (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
              (TopologicalSpace.Opens.mem_top _)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom f) := by
  classical
  haveI := Module.Free.of_isPerfPair p
  haveI := Module.Finite.of_isPerfPair p
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set R := supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))) with hR
  let toFF : R →+* (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
      (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
      (TopologicalSpace.Opens.mem_top _)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    toFF.toAlgebra
  haveI : IsFractionRing R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField := by
    haveI : IsDomain (CommRingCat.of R) := ‹IsDomain R›
    exact AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ
    hσs k (FractionRing (AddMonoidAlgebra k M))
  let e : FractionRing (AddMonoidAlgebra k M) ≃ₐ[R]
      (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ _
  exact ⟨(RingHomClass.toRingHom e).comp (algebraMap (AddMonoidAlgebra k M)
    (FractionRing (AddMonoidAlgebra k M))), e.commutes⟩

/-- **The logarithmic volume form of a toric chart.** For a salient rational polyhedral cone `σ`
there is a nonzero rational `1`-canonical form `θ` on `X_σ` whose order along a prime divisor `Γ''`
is minus the coefficient in the boundary of a toroidal embedding of any prime divisor `Γ` of `X`
below a common prime divisor `Γ'` of a scheme `W` with `g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. -/
private theorem exists_logForm_theta (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))]
    [IsLocallyNoetherian
      (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))] :
    ∃ θ : RationalPluriForms (sToric k (σ : Set (ℝ ⊗[ℤ] N))) (Module.finrank ℤ N) 1,
      θ ≠ 0 ∧
      ∀ {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {U : X.Opens} (_ : IsToroidalEmbedding sX U)
        {W : Scheme.{u}} (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))
        (_ : g ⁻¹' (U : Set X)ᶜ =
          c ⁻¹' ((toricBoundary k ℝ (uliftDualPairing.{u} ℤ N) σ).support :
            Set (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))))
        (Γ' : Mori.PrimeDivisor W) (Γ : Mori.PrimeDivisor X)
        (Γ'' : Mori.PrimeDivisor
          (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))),
        g Γ'.genericPoint = Γ.genericPoint → c Γ'.genericPoint = Γ''.genericPoint →
        boundaryDivisor U Γ = -Γ''.ordForm θ := by
  classical
  haveI := Module.Free.isAddTorsionFree (ULift.{u} (Module.Dual ℤ N))
  haveI hnormal :
      IsNormal (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k (uliftDualPairing.{u} ℤ N) hσ
      hσs
  obtain ⟨ε, hε⟩ := exists_ringHom_functionField_aux' (k := k) (uliftDualPairing.{u} ℤ N) hσ hσs
  obtain ⟨D, hD, -⟩ := PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor
    (k := k) (uliftDualPairing.{u} ℤ N) hσ hσs
  let b0 : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℤ (ULift.{u} (Module.Dual ℤ N)) :=
    (Module.Free.chooseBasis ℤ N).dualBasis.map (uliftDualPairing.{u} ℤ N).toPerfPair.symm
  let b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ (ULift.{u} (Module.Dual ℤ N)) :=
    b0.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm)
  letI sX : affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N)) ⟶
      Spec (.of k) :=
    sToric k (σ : Set (ℝ ⊗[ℤ] N))
  letI := Mori.functionFieldAlgebra sX
  letI := ε.toAlgebra
  have hθ := PointedCone.IsRationalPolyhedral.hasDivisor_logForm (uliftDualPairing.{u} ℤ N) hσ hσs
    hε b D hD
  refine ⟨Mori.RationalTopForms.toPluriForms sX (logForm k
      (affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N))).functionField ⇑b),
    RationalTopForms.toPluriForms_ne_zero hθ.1,
    fun {X} {sX'} {U} hU {W} g c hgc Γ' Γ Γ'' hΓ hΓ'' => ?_⟩
  exact hU.boundaryDivisor_apply_eq_neg_ordForm_logForm (uliftDualPairing.{u} ℤ N) hσ hσs ε hε b g
    c hgc Γ' Γ Γ'' hΓ hΓ''

end ToricForm

/-- **Ratio of two rational forms.** On a normal variety `W` of dimension `n` over a perfect field,
for nonzero rational forms `τ` (of degree `m`) and `ω` (of degree `1`), there is a nonzero rational
function `ρ` with `ord_Γ(τ) = ord_Γ(ρ) + m · ord_Γ(ω)` for every prime divisor `Γ`. The two
structure morphisms are allowed to differ by an equality, so that forms obtained by pulling back
along different étale morphisms can be compared. -/
private theorem exists_ord_ratio {k : Type u} [Field k] [PerfectField k] {W : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] {s₁ s₂ : W ⟶ Spec (.of k)} (h : s₁ = s₂)
    [LocallyOfFiniteType s₁] {n : ℕ} (hn : topologicalKrullDim W = n) {m : ℤ}
    (τ : RationalPluriForms s₁ n m) (hτ : τ ≠ 0) (ω : RationalPluriForms s₂ n 1) (hω : ω ≠ 0) :
    ∃ ρ : W.functionField, ρ ≠ 0 ∧ ∀ Γ : Mori.PrimeDivisor W,
      Γ.ordForm τ = W.ord ρ Γ.genericPoint + m * Γ.ordForm ω := by
  subst h
  letI := functionFieldAlgebra s₁
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := s₁) hn
  obtain ⟨b⟩ := MMP.Fourfold.exists_basis_topForms (sX := s₁) hn
  have he : (ZTensorPower.basis b m).repr τ () ≠ 0 := repr_ne_zero_of_ne_zero b hτ
  have hc : (ZTensorPower.basis b 1).repr ω () ≠ 0 := repr_ne_zero_of_ne_zero b hω
  refine ⟨(ZTensorPower.basis b m).repr τ () * (((ZTensorPower.basis b 1).repr ω ()) ^ m)⁻¹,
    mul_ne_zero he (inv_ne_zero (zpow_ne_zero m hc)), fun Γ => ?_⟩
  obtain ⟨N, hN⟩ := Γ.exists_ordForm_eq_ord_add_mul hd b
  rw [hN m τ hτ, hN 1 ω hω, Scheme.ord_mul he (inv_ne_zero (zpow_ne_zero m hc)), ← zpow_neg_one,
    Mori.ord_zpow _ (zpow_ne_zero m hc), Mori.ord_zpow _ hc]
  ring

/-- **Local equation of a divisor from an étale chart.** Let `g : W ⟶ X` and `c : W ⟶ Y` be étale
morphisms of normal varieties of dimension `n` over a perfect field, compatible with the structure
morphisms, `τ` and `θ` nonzero rational `1`-canonical forms on `X` and `Y`, and `D` a divisor on
`X` with `coeff_Γ D = ord_Γ(τ) - ord_{Γ''}(θ)` whenever the prime divisors `Γ`, `Γ''` of `X`, `Y`
are the images of a common prime divisor `Γ'` of `W`. Then `D` has a local equation near `g z`
for every `z ∈ W`. -/
private theorem exists_isLocalEquation_of_chart {k : Type u} [Field k] [PerfectField k]
    {X Y W : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (g : W ⟶ X) [Etale g] (c : W ⟶ Y) [Etale c] (hc : c ≫ sY = g ≫ sX)
    {n : ℕ} (hnX : topologicalKrullDim X = n) (hnY : topologicalKrullDim Y = n)
    (θ : RationalPluriForms sY n 1) (hθ : θ ≠ 0) (τ : RationalPluriForms sX n 1) (hτ : τ ≠ 0)
    (D : Divisor X)
    (hD : ∀ (Γ' : Mori.PrimeDivisor W) (Γ : Mori.PrimeDivisor X) (Γ'' : Mori.PrimeDivisor Y),
      g Γ'.genericPoint = Γ.genericPoint → c Γ'.genericPoint = Γ''.genericPoint →
        D.coeff Γ = Γ.ordForm τ - Γ''.ordForm θ) (z : W) :
    ∃ U : X.Opens, g z ∈ U ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation U φ := by
  haveI hdg := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  haveI hdc := (isDominant_and_topologicalKrullDim_eq_of_etale sY c).1
  have hnW : topologicalKrullDim W = n :=
    ((isDominant_and_topologicalKrullDim_eq_of_etale sX g).2).trans hnX
  haveI : LocallyOfFiniteType (g ≫ sX) := inferInstance
  have h1 : pullbackRationalPluriForms sX g τ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sX g hnX hτ
  have h2 : pullbackRationalPluriForms sY c θ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sY c hnY hθ
  obtain ⟨ρ, hρ0, hρ⟩ := exists_ord_ratio hc.symm hnW (pullbackRationalPluriForms sX g τ) h1
    (pullbackRationalPluriForms sY c θ) h2
  obtain ⟨φ, hφ⟩ := MMP.Positivity.exists_units_of_ne_zero hρ0
  refine Divisor.exists_isLocalEquation_of_etale g z D ⊤ trivial φ ?_
  intro Γ' Γ _ hΓ
  obtain ⟨Γ'', hΓ''⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq c Γ'
  have e1 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sX g hnX τ hΓ
  have e2 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sY c hnY θ hΓ''.symm
  have h3 := hρ Γ'
  rw [hφ, hD Γ' Γ Γ'' hΓ hΓ''.symm, ← e1, ← e2]
  rw [one_mul] at h3
  omega

section Chart

private lemma isNormal_of_etale_pullback {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {S V W : Scheme.{u}}
    (f : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) ⟶ S) (z : V ⟶ S) [Smooth z]
    (g : W ⟶ CategoryTheory.Limits.pullback f z) [Etale g] : IsNormal W := by
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id hσ hσs
  haveI : Smooth (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip ‹_›
  haveI : IsNormal (CategoryTheory.Limits.pullback f z) :=
    isNormal_of_smooth (CategoryTheory.Limits.pullback.fst f z)
  exact isNormal_of_etale g

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  {n : ℕ}

/-- The morphism `X_σ → 𝔸^n` of a toroidal chart. -/
private noncomputable def chartXφ (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)

private theorem chartXφ_over (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    chartXφ k σ φ hmaps ≫ 𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  unfold chartXφ
  rw [Category.assoc, AffineSpace.homOfVector_over]
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp

/-- The morphism `c` of a toroidal chart over `Spec k` is compatible with the structure morphisms:
`c ≫ pr₁ ≫ s_{X_σ} = c ≫ pr₂ ≫ q`. -/
private theorem chart_c_structure {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {DX : Divisor X} {x : X}
    (ch : ToroidalChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) sX DX x) :
    letI := ch.addCommGroup
    ch.c ≫ pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ ch.N →ₗ[ℤ] Module.Dual ℤ ch.N)
            (ch.σ : Set (ℝ ⊗[ℤ] ch.N)))))) =
      ch.c ≫ pullback.snd _ _ ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
  letI := ch.addCommGroup
  haveI := ch.free
  haveI := ch.finite
  have hxφ := chartXφ_over k ch.σ ch.φ ch.mapsTo
  have hZA : AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) ≫
      (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k)) = ch.q ≫ 𝟙 (Spec (.of k)) :=
    AffineSpace.homOfVector_over _ _
  have h := pullback.condition_assoc (f := chartXφ k ch.σ ch.φ ch.mapsTo)
    (g := AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down))
    (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))
  rw [hxφ, hZA] at h
  exact ch.c ≫= h

private theorem chart_compat {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {DX : Divisor X} {x : X}
    (ch : ToroidalChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) sX DX x) :
    letI := ch.addCommGroup
    (ch.c ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ ch.N →ₗ[ℤ] Module.Dual ℤ ch.N)
            (ch.σ : Set (ℝ ⊗[ℤ] ch.N)))))) =
      (ch.p ≫ pullback.fst sX ch.q) ≫ sX := by
  letI := ch.addCommGroup
  have h1 := chart_c_structure ch
  have hgs : (ch.p ≫ pullback.fst sX ch.q) ≫ sX =
      ch.p ≫ pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, pullback.condition]
    simp
  have h2 : ch.c ≫ pullback.snd _ _ ≫ ch.q ≫ 𝟙 (Spec (.of k)) =
      ch.p ≫ pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [← Category.assoc, ch.c_snd, Category.assoc]
  exact (Category.assoc _ _ _).trans (h1.trans (h2.trans hgs.symm))

/-- **Toroidal embeddings are étale locally toric**, with the chart compatible with the structure
morphisms: at a closed point `x` of `X` there are a lattice `N`, a cone `σ ⊆ N_ℝ`, a normal
variety `W` and étale morphisms `g : W ⟶ X`, `c : W ⟶ X_σ` over `k` with `g w = x` and
`g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. -/
private theorem exists_etale_chart {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {U : X.Opens} (hU : IsToroidalEmbedding sX U)
    {x : X} (hx : x ∈ closedPoints X) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module.Free ℤ N) (_ : Module.Finite ℤ N)
      (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)),
      PointedCone.IsRationalPolyhedral σ ∧ (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient ∧
      ∃ (W : Scheme.{u}) (w : W) (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))),
        Mori.IsNormalVariety k (g ≫ sX) ∧ Etale g ∧ Etale c ∧
        c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (σ : Set (ℝ ⊗[ℤ] N)))))) = g ≫ sX ∧ g.base w = x ∧
        g.base ⁻¹' (U : Set X)ᶜ =
          c.base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
              Set _) := by
  obtain ⟨ch⟩ := hU.isToroidal x hx
  letI := ch.addCommGroup
  haveI := ch.free
  haveI := ch.finite
  have hs := ch.isSNCChart
  haveI : Etale ch.q := hs.etale
  haveI : IsEmpty (ULift.{u} (Fin ch.n)) := by
    haveI : IsEmpty {E : Mori.PrimeDivisor (Spec (.of k)) //
        E ∈ (0 : Mori.Divisor (Spec (.of k))).support ∧ sX.base x ∈ E.support} := by
      refine ⟨fun e => ?_⟩
      simpa using e.2.1
    haveI : IsEmpty (Fin ch.n) := Function.isEmpty ch.i
    infer_instance
  haveI hZe : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := by
    haveI : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) ≫
        (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))) := by
      rw [AffineSpace.homOfVector_over]
      infer_instance
    exact Etale.of_comp _ (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))
  haveI hZs : Smooth (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := inferInstance
  haveI := ch.etale_p
  haveI := ch.etale_c
  haveI : Etale (CategoryTheory.Limits.pullback.fst sX ch.q) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback sX ch.q).flip inferInstance
  have hvar := ch.isVariety
  have hgs : (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q) ≫ sX =
      ch.p ≫ CategoryTheory.Limits.pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, CategoryTheory.Limits.pullback.condition]
    simp
  refine ⟨ch.N, ch.addCommGroup, ch.free, ch.finite, ch.σ, ch.isRationalPolyhedral, ch.salient,
    ch.W, ch.w, ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q,
    ch.c ≫ CategoryTheory.Limits.pullback.fst _ _, ⟨?_, ?_⟩, inferInstance, ?_, ?_, ch.fst_apply,
    ?_⟩
  · rw [hgs]
    exact hvar
  · exact isNormal_of_etale_pullback ch.isRationalPolyhedral ch.salient _ _ ch.c
  · infer_instance
  · exact chart_compat ch
  · have e : ((Mori.boundaryDivisor U).supp : Set X) = (U : Set X)ᶜ := by
      rw [hU.supp_boundaryDivisor]; rfl
    exact (congrArg (fun S => (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q).base ⁻¹' S)
      e).symm.trans ch.preimage_supp

end Chart

/-- **The log canonical divisor of a toroidal embedding is Cartier.** Let `X` be a normal variety
of dimension `n` over an algebraically closed field `k`, `U ⊆ X` a toroidal embedding with
boundary `D_U`, and `ω` a nonzero rational `1`-canonical form on `X`. Then `div(ω) + D_U` is a
Cartier divisor. -/
@[mmp "lem_tsr_sing_log_cartier"]
public theorem isCartier_divisorOfForm_add_boundaryDivisor {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {U : X.Opens} (hU : IsToroidalEmbedding sX U) {n : ℕ} (hn : topologicalKrullDim X = n)
    {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω + boundaryDivisor U).IsCartier := by
  classical
  intro x₀
  obtain ⟨p, hpcl, hpclosed⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1 sX
    (closure {x₀}) isClosed_closure ⟨x₀, subset_closure rfl⟩
  have hxp : x₀ ⤳ p := specializes_iff_mem_closure.2 hpcl
  obtain ⟨N, _, _, _, σ, hrp, hsal, W, w, g, c, hWnv, hg, hc, hcomm, hwp, hbdry⟩ :=
    exists_etale_chart hU hpclosed
  haveI := hg
  haveI := hc
  obtain ⟨hvar, hWnorm⟩ := hWnv
  haveI := hvar.toIsIntegral
  haveI := hvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI := hWnorm
  haveI := Module.Free.isAddTorsionFree (ULift.{u} (Module.Dual ℤ N))
  let Y := affineToricVariety k ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N))
  let sY : Y ⟶ Spec (.of k) := sToric k (σ : Set (ℝ ⊗[ℤ] N))
  have hYvar : Mori.IsVariety k sY :=
    isVariety_affineToricVariety (k := k) (uliftDualPairing.{u} ℤ N) hrp
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsNormal Y := PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k
    (uliftDualPairing.{u} ℤ N) hrp hsal
  have hdY : topologicalKrullDim Y = (Module.finrank ℤ N : WithBot ℕ∞) :=
    PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety k
      (uliftDualPairing.{u} ℤ N) hrp hsal
  let ι : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom)
  haveI : IsIso ι := isIso_xi.{u} (k := k) (σ : Set (ℝ ⊗[ℤ] N))
  haveI : Etale (c ≫ ι) := inferInstance
  have hcomm' : (c ≫ ι) ≫ sY = g ≫ sX := by
    rw [Category.assoc]
    show c ≫ (Spec.map (CommRingCat.ofHom
        (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom)
      ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (uliftDualPairing.{u} ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))))) = _
    rw [xi_comp_structure]
    exact hcomm
  have hbdry' : g ⁻¹' (U : Set X)ᶜ =
      (c ≫ ι) ⁻¹' ((toricBoundary k ℝ (uliftDualPairing.{u} ℤ N) σ).support : Set Y) := by
    have h := preimage_support_toricBoundary_xi (k := k) hrp hsal
    ext z
    have h1 := Set.ext_iff.mp hbdry z
    have h2 := Set.ext_iff.mp h (c z)
    simp only [Set.mem_preimage] at h1 h2 ⊢
    rw [Scheme.Hom.comp_apply]
    exact h1.trans h2.symm
  have hdW : topologicalKrullDim W = n := by
    rw [(isDominant_and_topologicalKrullDim_eq_of_etale sX g).2, hn]
  have hnY : topologicalKrullDim Y = n := by
    rw [← hdW, (isDominant_and_topologicalKrullDim_eq_of_etale sY (c ≫ ι)).2]
  obtain rfl : Module.finrank ℤ N = n := by
    exact_mod_cast hdY.symm.trans hnY
  obtain ⟨θ, hθ0, hθb⟩ := exists_logForm_theta (k := k) (N := N) hrp hsal
  obtain ⟨V, hV, φ', hφ'⟩ := exists_isLocalEquation_of_chart (sX := sX) (sY := sY) g (c ≫ ι)
    hcomm' hn hnY θ hθ0 ω hω (divisorOfForm ω + boundaryDivisor U)
    (fun Γ' Γ Γ'' hΓ hΓ'' => by
      rw [DivisorWithCoeffs.coeff_add, coeff_divisorOfForm]
      have := hθb hU g (c ≫ ι) hbdry' Γ' Γ Γ'' hΓ hΓ''
      change Γ.ordForm ω + boundaryDivisor U Γ = _
      rw [this]
      ring) w
  refine ⟨V, ?_, φ', hφ'⟩
  have hgV : p ∈ V := by
    rw [← hwp]
    exact hV
  exact V.isOpen.stableUnderGeneralization hxp hgV

end MMP.IsToroidalEmbedding
