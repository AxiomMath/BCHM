module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeDivisorOutsideTorus
public import MMP.AlgebraicGeometry.Toric.Divisor.Valuation
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationSingle
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

/-!
# Characters along the boundary divisors of a toric normalized blow-up

Let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone, `A ⊆ P_σ` a finite nonempty set of
lattice points and `π : X_{σ,A} → X_σ` the normalized blow-up of the affine toric variety
`X_σ = Spec ℂ[P_σ]` along the monomial ideal sheaf `I_A`. Since `π` is birational, the function
field of `X_{σ,A}` is `ℂ(M)`, and each character `χ^m`, `m ∈ M`, is a rational function on
`X_{σ,A}`. Let `ι_σ : T_N → X_σ` be the embedding of the torus. If `D` is a prime divisor of
`X_{σ,A}` contained in `X_{σ,A} \ π⁻¹(ι_σ(T_N))`, then there is a ray `ρ'` of the linearity
subdivision `Σ_A`, with primitive generator `v_{ρ'}`, such that `v_D(χ^m) = ⟨m, v_{ρ'}⟩` for
every `m ∈ M`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_ray_linearitySubdivision_ord_character`: for a prime
  divisor `D` of `X_{σ,A}` disjoint from `π⁻¹(ι_σ(T_N))` there is a ray `ρ'` of `Σ_A`, with
  primitive generator `v`, such that `v_D(χ^m) = ⟨m, v⟩` for all `m ∈ M`.

## Implementation notes

The reals are replaced by an arbitrary linearly ordered field `𝕜`, and the lattices are encoded by
a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank. The ideal sheaf `I_A` is
`Scheme.IdealSheafData.ofIdealTop` of the image of `monomialIdeal ℂ P_σ A` in the global sections
of `Spec ℂ[P_σ]`, and `hI` is the finiteness argument of `normalizedBlowUp`.

The identification of the function field of `X_{σ,A}` with `ℂ(M)` through `π` is recorded by a
family `φ : M → K(X_{σ,A})ˣ`: for each `m`, there are `a, b ∈ ℂ[P_σ]` with `b ≠ 0` and `a = χ^m b`
in `ℂ[M]`, and `φ m · π^*b = π^*a` in `K(X_{σ,A})`, where `π^*` is the pullback of global sections
followed by the inclusion `𝒪 ⟶ 𝒦`. Since `X_{σ,A}` is integral and `π` is dominant, `π^*b ≠ 0`, so
this determines `φ m`, which is `χ^m`. The order `v_D` is `Mori.PrimeDivisor.ord`, defined on
locally Noetherian normal schemes; these properties of `X_{σ,A}` are instance arguments.

A ray of `Σ_A` is a member `ρ'` of `linearitySubdivision 𝕜 p σ A hA` whose linear span has rank
one, and its primitive generator `v` is recorded by its defining property, as in
`PointedCone.IsRayOf`. The divisor `D` lies in the complement of `π⁻¹(ι_σ(T_N))` when its support
is disjoint from the preimage under `π` of the set-theoretic range of `ι_σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*][KKMS73], I.2
-/

open CategoryTheory AlgebraicGeometry TensorProduct Opposite

public section

namespace MMP

/-! ### Auxiliary facts on open immersions and function fields -/

/-- A scheme with an open immersion into a normal scheme is normal. -/
private theorem isNormal_of_isOpenImmersion_dv {A B : Scheme.{0}} [IsNormal B] (f : A ⟶ B)
    [IsOpenImmersion f] : IsNormal A := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · haveI := IsNormal.stalk_isDomain (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  · haveI := IsNormal.stalk_normal (X := B) (f x)
    haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
    exact (IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv)

/-- The extension of function fields along a dominant morphism sends the germ of a global section
to the germ of its pullback. -/
private theorem functionFieldMap_germToFunctionField_top {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (g : Y ⟶ X) [IsDominant g] (a : Γ(X, ⊤)) :
    functionFieldMap g (X.germToFunctionField ⊤ a) =
      Y.germToFunctionField ⊤ (g.appTop.hom a) := by
  have hY : genericPoint Y ∈ g ⁻¹ᵁ (⊤ : X.Opens) := trivial
  have hx : g (genericPoint Y) ∈ (⊤ : X.Opens) := trivial
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨g (genericPoint Y), trivial⟩⟩
  haveI : Nonempty (g ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Y, trivial⟩⟩
  have h1 := MMP.Mori.functionFieldMap_algebraMap_stalk g (genericPoint Y)
    (X.presheaf.germ (⊤ : X.Opens) (g (genericPoint Y)) hx a)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := (⊤ : X.Opens)) hx a] at h1
  erw [Scheme.Hom.germ_stalkMap_apply g (⊤ : X.Opens) (genericPoint Y) hx a] at h1
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := g ⁻¹ᵁ (⊤ : X.Opens)) hY _]
    at h1
  exact h1

/-- The image in `K(X)` of a global section, through `𝒪_X ⟶ 𝒦_X`, is its germ at the generic
point. -/
private theorem rationalFunctionsEquiv_toRationalFunctionsPresheaf {X : Scheme.{0}}
    [IsIntegral X] (s : Γ(X, ⊤)) :
    Mori.rationalFunctionsEquivFunctionField X
      (Mori.rationalFunctionsPresheafTopEquiv X
        (((Mori.toRationalFunctionsPresheaf X).app (op ⊤)).hom s)) =
      X.germToFunctionField ⊤ s := by
  refine ((Mori.rationalFunctionsEquivFunctionField X).symm_apply_eq.1 ?_).symm
  funext Z
  exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) (⊤ : X.Opens) s trivial Z trivial

private theorem ΓSpecIso_inv_hom_hom_apply (R : CommRingCat.{0}) (y : R) :
    (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom y) = y := by
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id y
  rwa [CommRingCat.comp_apply] at this

private theorem ΓSpecIso_hom_inv_hom_apply (R : CommRingCat.{0}) (y : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom y) = y := by
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).hom_inv_id y
  rwa [CommRingCat.comp_apply] at this

/-- `Spec` of a ring map acts on the global sections `ΓSpecIso` by the ring map. -/
private theorem specMap_appTop_ΓSpecIso_inv {R S : CommRingCat.{0}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x) =
      (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f)
    ((Scheme.ΓSpecIso R).inv.hom x)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, ΓSpecIso_inv_hom_hom_apply] at h
  calc _ = (Scheme.ΓSpecIso S).inv.hom ((Scheme.ΓSpecIso S).hom.hom
        ((Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x))) :=
        (ΓSpecIso_hom_inv_hom_apply S _).symm
    _ = _ := by rw [h]

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot_dv {M : Type*} [AddCommGroup M]
    (P : AddSubmonoid M) {A : Set M} (hA : A.Nonempty) (hAP : A ⊆ P) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P A)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (supportedSubalgebra ℂ P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (supportedSubalgebra ℂ P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom
      (monomialIdeal ℂ P A) = ⊥ := h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : (⟨AddMonoidAlgebra.of' ℂ M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hAP ha⟩ : supportedSubalgebra ℂ P) ∈ monomialIdeal ℂ P A :=
    Ideal.subset_span ⟨a, ha, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' ℂ M a = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 hmem)
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4

private theorem supportedSubalgebra_mono_of_le_dv {M : Type*} [AddCommGroup M]
    {S S' : AddSubmonoid M} (h : S ≤ S') : supportedSubalgebra ℂ S ≤ supportedSubalgebra ℂ S' :=
  AddMonoidAlgebra.supported_mono (SetLike.coe_subset_coe.mpr h)

private theorem toricMonoid_le_of_subset {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {S T : Set (𝕜 ⊗[ℤ] N)} (h : S ⊆ T) : toricMonoid 𝕜 p T ≤ toricMonoid 𝕜 p S :=
  fun m hm => by
    have hmem : ∀ (x : M) (T : Set (𝕜 ⊗[ℤ] N)), x ∈ toricMonoid 𝕜 p T ↔
        ∀ u ∈ T, 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] x) := fun _ _ => Iff.rfl
    rw [hmem] at hm ⊢
    exact fun u hu => hm u (h hu)

/-- The toric morphism of the identity of `N` is `Spec` of the inclusion of the monoid algebras. -/
private theorem toricMorphism_id_eq_dv {𝕜 M N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (k : Type*) [CommRing k] {σ σ' : Set (𝕜 ⊗[ℤ] N)}
    (hσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) σ σ') (hle) :
    toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) hσ =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (hle : supportedSubalgebra k (toricMonoid 𝕜 p σ') ≤
          supportedSubalgebra k (toricMonoid 𝕜 p σ))).toRingHom) := by
  unfold toricMorphism
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

set_option maxHeartbeats 1600000 in
/-- The local form of the statement: if an open immersion `j` from the affine toric variety of a
salient rational polyhedral cone `σ' ⊆ σ` into `X` lifts the toric morphism to `X_σ`, and `D` is a
prime divisor of `X` through the image of `j` missing the preimage of the torus, then `D` has
order `⟨m, v⟩` along `χ^m` for the primitive generator `v` of a ray `ρ` of `σ'`. -/
private theorem exists_ray_ord_character_of_isOpenImmersion
    {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ σ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ' : PointedCone.IsRationalPolyhedral σ') (hσ's : (σ' : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {S : Set (𝕜 ⊗[ℤ] N)} (hS : (σ' : Set (𝕜 ⊗[ℤ] N)) = S)
    (hle : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
      supportedSubalgebra ℂ (toricMonoid 𝕜 p S))
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (π : X ⟶ affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (j : affineToricVariety ℂ 𝕜 p S ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom))
    (hpre : π.base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base =
      Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p S)).val.toRingHom) ≫ j).base)
    (φ : M → (Mori.RationalFunctions X)ˣ)
    (hφ : ∀ m : M, ∃ a b : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      b ≠ 0 ∧ (a : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m * b ∧
      (φ m : Mori.RationalFunctions X) *
          Mori.rationalFunctionsPresheafTopEquiv _
            (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
              (π.appTop.hom
                ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                  (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b))) =
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            (π.appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))))
    (D : Mori.PrimeDivisor X)
    (hD : Disjoint D.support (π.base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
      (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base))
    (hDj : D.genericPoint ∈ Set.range j.base) :
    ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf p ρ σ' ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      ∀ m : M, Mori.PrimeDivisor.ord D (φ m) = p m v := by
  classical
  subst hS
  obtain ⟨y₀, hy₀⟩ := hDj
  haveI : Nonempty (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))) := ⟨y₀⟩
  haveI : IsIntegral (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))) :=
    isIntegral_of_isOpenImmersion j
  haveI : IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))) :=
    isLocallyNoetherian_of_isOpenImmersion j
  haveI : IsNormal (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))) :=
    isNormal_of_isOpenImmersion_dv j
  haveI : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense ⟨_, y₀, rfl⟩⟩
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra ℂ M) := inferInstance
  obtain ⟨D₀, hD₀⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff j D).2 ⟨y₀, hy₀⟩
  have hg : j D₀.genericPoint = D.genericPoint := by
    rw [← OpenWeilRestriction.genericPoint_primeDivisorMap j D₀, hD₀]
  have hdisj : Disjoint (D₀.idealSheaf.support : Set (affineToricVariety ℂ 𝕜 p
      (σ' : Set (𝕜 ⊗[ℤ] N))))
      (Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) := by
    rw [Set.disjoint_left]
    intro y hy hyr
    have h1 : j y ∈ D.support := by
      rw [← hD₀]
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff j D₀ y).2 hy
    have h2 : j y ∈ π.base ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base := by
      rw [hpre]
      obtain ⟨t, rfl⟩ := hyr
      exact ⟨t, rfl⟩
    exact Set.disjoint_left.1 hD h1 h2
  obtain ⟨ρ, hρ, hDρ⟩ :=
    PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor p hσ' hσ's D₀
      hdisj
  obtain ⟨v, ⟨hv, hρv⟩, -⟩ := PointedCone.IsRayOf.existsUnique_primitive_generator hσ' hσ's hρ
  refine ⟨ρ, v, hρ, hv, hρv, fun m => ?_⟩
  obtain ⟨a, b, hb, hab, hφm⟩ := hφ m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Mori.RationalFunctions
      (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))))ˣ,
      Mori.rationalFunctionsEquivFunctionField
        (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))
          (ψ : Mori.RationalFunctions (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))) =
        functionFieldMap j (Mori.rationalFunctionsEquivFunctionField X
          (φ m : Mori.RationalFunctions X)) := by
    refine ⟨Units.map ((Mori.rationalFunctionsEquivFunctionField
      (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))).symm.toRingHom.comp
      ((functionFieldMap j).comp (Mori.rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
      (φ m), ?_⟩
    exact RingEquiv.apply_symm_apply _ _
  obtain ⟨a', ha'⟩ : ∃ a' : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))),
      a' = Subalgebra.inclusion hle a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N))),
      b' = Subalgebra.inclusion hle b := ⟨_, rfl⟩
  have hb'ne : b' ≠ 0 := by
    intro h
    apply hb
    refine Subalgebra.inclusion_injective hle ?_
    rw [← hb', h]
    exact (map_zero _).symm
  have hrel : (ψ : Mori.RationalFunctions (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
              (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b')) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
              (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a')) := by
    apply (Mori.rationalFunctionsEquivFunctionField
      (affineToricVariety ℂ 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))).injective
    rw [map_mul, hψ, rationalFunctionsEquiv_toRationalFunctionsPresheaf,
      rationalFunctionsEquiv_toRationalFunctionsPresheaf]
    have h1 := congrArg (fun z => functionFieldMap j (Mori.rationalFunctionsEquivFunctionField X z))
      hφm
    simp only [map_mul, rationalFunctionsEquiv_toRationalFunctionsPresheaf,
      functionFieldMap_germToFunctionField_top] at h1
    have e : ∀ c : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        j.appTop.hom (π.appTop.hom ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
          (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom c)) =
        (Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
          (toricMonoid 𝕜 p (σ' : Set (𝕜 ⊗[ℤ] N)))))).inv.hom (Subalgebra.inclusion hle c) := by
      intro c
      have h2 : ∀ x, j.appTop.hom (π.appTop.hom x) = (j ≫ π).appTop.hom x := fun x => rfl
      rw [h2, hj]
      exact specMap_appTop_ΓSpecIso_inv _ _
    rw [e, e] at h1
    rw [ha', hb']
    exact h1
  have hord := PointedCone.IsRayOf.ord_eq_monomialValuation p hσ' hρ hv hρv D₀ hDρ
    (FractionRing (AddMonoidAlgebra ℂ M)) a' b' hb'ne ψ hrel
  have hb'' : algebraMap (AddMonoidAlgebra ℂ M) (FractionRing (AddMonoidAlgebra ℂ M))
      (b' : AddMonoidAlgebra ℂ M) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective (AddMonoidAlgebra ℂ M)
      (FractionRing (AddMonoidAlgebra ℂ M)))).2 ?_
    exact fun h0 => hb'ne (Subtype.ext h0)
  have hab' : (a' : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m * (b' : AddMonoidAlgebra ℂ M) := by
    rw [ha', hb']
    exact hab
  rw [hab', map_mul, mul_div_assoc, div_self hb'', mul_one, AddMonoidAlgebra.of'_apply,
    monomialValuation_single ℂ p v (one_mem _) m] at hord
  have hord1 : Mori.PrimeDivisor.ord D₀ ψ = Mori.PrimeDivisor.ord D (φ m) := by
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' D₀ ψ,
      hψ, MMP.Positivity.ord_functionFieldMap_of_isIso j D₀ D hg _,
      ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' D
        (φ m)]
  rw [← hord1]
  exact_mod_cast hord

/-- **Characters along the boundary divisors of a normalized blow-up** (KKMS I.2). Let
`σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, `A ⊆ P_σ` finite and nonempty, and
`π : X_{σ,A} ⟶ X_σ` the normalized blow-up along the monomial ideal `I_A`. Let `φ m` be the
character `χ^m` as a rational function on `X_{σ,A}`, given by `φ m · π^*b = π^*a` for some
`0 ≠ b ∈ ℂ[P_σ]` and `a = χ^m b`. If the prime divisor `D` of `X_{σ,A}` is disjoint from
`π⁻¹(ι_σ(T_N))`, there is a ray `ρ'` of the linearity subdivision `Σ_A`, with primitive generator
`v`, such that `v_D(χ^m) = ⟨m, v⟩` for every `m ∈ M`. -/
@[mmp "lem_tsr_normalized_blowup_divisor_valuation"]
public theorem PointedCone.IsRationalPolyhedral.exists_ray_linearitySubdivision_ord_character
    {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    [IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)]
    [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)]
    (φ : M → (Mori.RationalFunctions
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))ˣ)
    (hφ : ∀ m : M, ∃ a b : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      b ≠ 0 ∧ (a : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.of' ℂ M m * b ∧
      (φ m : Mori.RationalFunctions _) *
          Mori.rationalFunctionsPresheafTopEquiv _
            (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
              ((normalizedBlowUp _ hI).appTop.hom
                ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                  (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b))) =
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp _ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))))
    (D : Mori.PrimeDivisor (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI))
    (hD : Disjoint D.support ((normalizedBlowUp _ hI).base ⁻¹' Set.range (Spec.map
      (CommRingCat.ofHom
        (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      ρ ∈ linearitySubdivision 𝕜 p σ A hA ∧
      Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1 ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
      ∀ m : M, Mori.PrimeDivisor.ord D (φ m) = p m v := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsDomain (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  have hℐ := ofIdealTop_monomialIdeal_ne_bot_dv (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (A := (A : Set M)) (by simpa using hA) hAσ
  haveI : IsIntegral (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))) :=
    isIntegral_blowUp _ hℐ
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    Scheme.isIntegral_normalizationScheme _ hI
  obtain ⟨U, ι, hcov, hcomp, -, hpre⟩ :=
    PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
      p hσ hσs A hA hAσ hI
  have hDU : D.genericPoint ∈ (⨆ a, U a) := by rw [hcov]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hDU
  obtain ⟨σa, hσa, hσarat, hσasal⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA a.2
  have hsub : {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a : M)) u =
      orderFunction 𝕜 p A hA u} ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := fun u hu => hu.1
  have hle := supportedSubalgebra_mono_of_le_dv (toricMonoid_le_of_subset p hsub)
  have hj : ((ι a).hom ≫ (U a).ι) ≫ normalizedBlowUp _ hI =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) := by
    rw [Category.assoc, hcomp a]
    exact toricMorphism_id_eq_dv p ℂ _ hle
  have hDj : D.genericPoint ∈ Set.range ((ι a).hom ≫ (U a).ι).base := by
    refine ⟨(ι a).inv ⟨D.genericPoint, ha⟩, ?_⟩
    have h := congrArg (fun f : (U a).toScheme ⟶ (U a).toScheme => f.base ⟨D.genericPoint, ha⟩)
      (ι a).inv_hom_id
    exact congrArg (U a).ι.base h
  obtain ⟨ρ, v, hρ, hv, hρv, hord⟩ := exists_ray_ord_character_of_isOpenImmersion p hσarat
    hσasal hσa hle (normalizedBlowUp _ hI) ((ι a).hom ≫ (U a).ι) hj (hpre a) φ hφ D hD hDj
  exact ⟨ρ, v, ⟨a, a.2, σa, hσa, hρ.1⟩, hρ.2, hv, hρv, hord⟩

end MMP

end
