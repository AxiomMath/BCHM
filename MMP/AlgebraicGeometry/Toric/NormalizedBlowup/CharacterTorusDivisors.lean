module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.TorusIso
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint

/-!
# Characters along prime divisors of a normalized blow-up meeting the torus

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral
cone, and let `A ⊆ P_σ` be a finite nonempty set of lattice points of the dual cone. Let
`π : X_{σ,A} → X_σ` be the normalized blow-up of `X_σ = Spec k[P_σ]` along the monomial ideal
`I_A = (χ^a : a ∈ A)`. Since `π` is birational, the function field of `X_{σ,A}` is identified with
`k(M)` through `π`. Let `ι_σ : T_N = Spec k[M] → X_σ` be the inclusion of the torus. If `D` is a
prime divisor of `X_{σ,A}` meeting `π⁻¹(ι_σ(T_N))`, then the order of vanishing of every
character along `D` is zero: `v_D(χ^m) = 0` for all `m ∈ M`.

## Main results

* `PointedCone.IsRationalPolyhedral.ord_character_normalizedBlowUp_eq_zero`: for a prime divisor
  `D` of `X_{σ,A}` meeting `π⁻¹(ι_σ(T_N))`, `v_D(χ^m) = 0`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary field `k` and `ℝ` by a linearly ordered field
`𝕜`; the lattices are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite
rank. The ideal sheaf `I_A` is passed as `ℐ` together with its defining equation `hℐ`, and `hI`
is the finiteness condition under which `normalizedBlowUp` is formed.

The character `χ^m` on `X_{σ,A}` is the unit `φ` of the ring of rational functions
`K(X_{σ,A})` characterized by `φ · π^*b = π^*a`, for elements `a, b` of `k[P_σ]` with `b ≠ 0` and
`a = χ^m b` in `k[M]`. Here `π^*` is the pullback of global sections
`Γ(X_σ, 𝒪) ≅ k[P_σ] → Γ(X_{σ,A}, 𝒪)`, followed by the inclusion `𝒪 ⟶ 𝒦`. Since `π` is
birational, `π^*b ≠ 0` and this is the image of `χ^m = a / b ∈ k(M)` under the identification of
function fields.

The order of vanishing `Mori.PrimeDivisor.ord` is defined on locally Noetherian normal schemes, so
normality and local Noetherianity of `X_{σ,A}` are taken as instance arguments; both hold for the
normalized blow-up of the variety `X_σ`. The condition that `D` meets `π⁻¹(ι_σ(T_N))` is that
some point of the support of `D` maps under `π` into the image of `ι_σ : Spec k[M] → X_σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*][KKMS73], Chapter I,
  §2
-/

open TensorProduct AlgebraicGeometry CategoryTheory Opposite

public section

namespace MMP

universe u

/-- A rational function that is, at the generic point of a prime divisor `E`, the quotient of two
global sections `sa`, `sb` with `sb` not zero at that point, and whose quotient is a unit of the
local ring, has order zero along `E`. -/
private lemma ord_eq_zero_of_germ_mul_eq {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (E : Mori.PrimeDivisor X) (sa sb : Γ(X, ⊤)) (u : E.localRing) (hu : IsUnit u)
    (hne : X.presheaf.germ ⊤ E.genericPoint trivial sb ≠ 0)
    (hmul : u * X.presheaf.germ ⊤ E.genericPoint trivial sb =
      X.presheaf.germ ⊤ E.genericPoint trivial sa)
    (φ : (Mori.RationalFunctions X)ˣ)
    (hφ : (φ : Mori.RationalFunctions X) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom sb) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom sa)) :
    E.ord φ = 0 := by
  have hcomp : ∀ s : Γ(X, ⊤),
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom s) E.component =
        E.toComponent.hom (X.presheaf.germ ⊤ E.genericPoint trivial s) := fun s =>
    (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤)
      (y := E.genericPoint) trivial E.specializes_genericPoint s).symm
  have hinj := Mori.stalkToRationalFunctions_injective (X := X) E.genericPoint_mem_component
  have hne' : E.toComponent.hom (X.presheaf.germ ⊤ E.genericPoint trivial sb) ≠ 0 := by
    intro h0
    exact hne (hinj (by rw [h0, map_zero]))
  haveI := (Mori.RationalFunctions.isField_stalk X E.component).isDomain
  have hφZ := congrFun hφ E.component
  rw [Pi.mul_apply, hcomp, hcomp] at hφZ
  have hφ' : E.toComponent.hom u = (φ : Mori.RationalFunctions X) E.component := by
    refine mul_right_cancel₀ hne' ?_
    rw [hφZ, ← map_mul, hmul]
  exact E.ord_eq_zero_of_isUnit hu hφ'

/-- If `j : T ⟶ X` is an open immersion with `T` integral and `s_a`, `s_b` are global sections of
`X` whose restrictions to `T` satisfy `χ * t_b = t_a` for a unit `χ`, with `t_b ≠ 0`, then at
`j w` the germs satisfy the same relation with a unit of the stalk, and the germ of `s_b`
is nonzero. -/
private lemma exists_isUnit_germ_mul_eq {X T : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] (j : T ⟶ X)
    [IsOpenImmersion j] (w : T) (η : X) (hw : j w = η) (sa sb : Γ(X, ⊤)) (ta tb χ : Γ(T, ⊤))
    (ha : j.appTop sa = ta) (hb : j.appTop sb = tb) (hχ : IsUnit χ) (hmul : χ * tb = ta)
    (htb : tb ≠ 0) :
    ∃ u : X.presheaf.stalk η, IsUnit u ∧
      u * X.presheaf.germ ⊤ η trivial sb = X.presheaf.germ ⊤ η trivial sa ∧
      X.presheaf.germ ⊤ η trivial sb ≠ 0 := by
  subst hw
  haveI : IsIso (j.stalkMap w) := IsOpenImmersion.instIsIsoCommRingCatStalkMap j w
  obtain ⟨e, hg⟩ : ∃ e : X.presheaf.stalk (j w) ≃+* T.presheaf.stalk w,
      ∀ s : Γ(X, ⊤), e (X.presheaf.germ ⊤ (j w) trivial s) =
      T.presheaf.germ ⊤ w trivial (j.appTop s) :=
    ⟨(asIso (j.stalkMap w)).commRingCatIsoToRingEquiv, fun s =>
      Scheme.Hom.germ_stalkMap_apply j ⊤ w trivial s⟩
  have hχ' : IsUnit (T.presheaf.germ ⊤ w trivial χ) := hχ.map (T.presheaf.germ ⊤ w trivial).hom
  refine ⟨e.symm (T.presheaf.germ ⊤ w trivial χ), hχ'.map e.symm, ?_, ?_⟩
  · apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hg, hg, ha, hb, ← map_mul, hmul]
  · intro h0
    have h1 := hg sb
    rw [h0, map_zero, hb] at h1
    exact htb (germ_injective_of_isIntegral T (U := ⊤) w trivial (by rw [← h1, map_zero]))

/-- If `π ∣_ ι(T)` is an isomorphism for an open immersion `ι : T ⟶ Y`, then `ι` lifts to an open
immersion `j : T ⟶ X` with `j ≫ π = ι`, whose image contains every point of `X` over `ι(T)`. -/
private lemma exists_openImmersion_lift {X Y T : Scheme.{u}} (π : X ⟶ Y) (ι : T ⟶ Y)
    [IsOpenImmersion ι] [IsIso (π ∣_ ι.opensRange)] :
    ∃ j : T ⟶ X, IsOpenImmersion j ∧ j ≫ π = ι ∧
      ∀ y : X, π y ∈ Set.range ι → y ∈ Set.range j := by
  let g : T ⟶ (π ⁻¹ᵁ ι.opensRange : X.Opens) := ι.isoOpensRange.hom ≫ inv (π ∣_ ι.opensRange)
  haveI : IsIso g := by infer_instance
  refine ⟨g ≫ (π ⁻¹ᵁ ι.opensRange).ι, inferInstance, ?_, ?_⟩
  · show ((_ ≫ _) ≫ _) ≫ π = ι
    simp only [Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]
  · intro y hy
    have hy' : y ∈ Set.range (π ⁻¹ᵁ ι.opensRange).ι := by
      rw [Scheme.Opens.range_ι]
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    obtain ⟨w, hw⟩ := Scheme.Hom.surjective g z
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw]⟩

private theorem isAddTorsionFree_of_isPerfPair'' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    IsAddTorsionFree M := by
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private theorem isUnit_of'_character {k M : Type*} [Field k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.of' k M m) :=
  IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k M (-m)) (by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def])

/-- **Characters along divisors meeting the torus.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational
polyhedral cone, `A ⊆ P_σ` finite and nonempty, and `π : X_{σ,A} → X_σ` the normalized blow-up
of `X_σ` along the monomial ideal sheaf `I_A`. Let `m ∈ M` and let `φ` be the unit `χ^m` of
`K(X_{σ,A})`, given by `φ · π^*b = π^*a` with `0 ≠ b ∈ k[P_σ]` and `a = χ^m b`. Then for every
prime divisor `D` of `X_{σ,A}` meeting `π⁻¹(ι_σ(T_N))`, `v_D(χ^m) = 0`. -/
@[mmp "lem_tsr_blow_torus_divisors_monomial"]
public theorem PointedCone.IsRationalPolyhedral.ord_character_normalizedBlowUp_eq_zero
    {k : Type*} [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hA₀ : A.Nonempty)
    (ℐ : (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData)
    (hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
        (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))
    (hI : ∀ V : (blowUp ℐ).Opens, IsCompact (V : Set (blowUp ℐ)) →
      (irreducibleComponents V).Finite)
    [IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)]
    [IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)]
    (m : M) (a b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hb : b ≠ 0) (hab : (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m * b)
    (φ : (Mori.RationalFunctions
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI))ˣ)
    (hφ : (φ : Mori.RationalFunctions
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) *
        Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp ℐ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b))) =
      Mori.rationalFunctionsPresheafTopEquiv _
          (((Mori.toRationalFunctionsPresheaf _).app (op ⊤)).hom
            ((normalizedBlowUp ℐ hI).appTop.hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))))
    (D : Mori.PrimeDivisor
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI))
    (hD : ∃ x ∈ D.support, (normalizedBlowUp ℐ hI).base x ∈
      Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base) :
    D.ord φ = 0 := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair'' p
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (AddMonoidAlgebra k M))) :=
    inferInstance
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  obtain ⟨hopen, -⟩ := PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) p hσ hσs hm₀ hray
  set ι : Spec (CommRingCat.of (AddMonoidAlgebra k M)) ⟶
      affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) :=
    Spec.map (CommRingCat.ofHom
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) with hι
  haveI : IsOpenImmersion ι := hopen
  haveI hiso : IsIso (normalizedBlowUp ℐ hI ∣_ ι.opensRange) :=
    PointedCone.IsRationalPolyhedral.isIso_normalizedBlowUp_restrict_torus p hσ hσs A hA hA₀ ℐ hℐ
      hI ι.opensRange rfl
  obtain ⟨x, hxD, hxU⟩ := hD
  have hspec : D.genericPoint ⤳ x := by
    rwa [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  have hηU : (normalizedBlowUp ℐ hI).base D.genericPoint ∈ ι.opensRange :=
    (hspec.map (normalizedBlowUp ℐ hI).continuous).mem_open ι.opensRange.isOpen hxU
  obtain ⟨j, hjopen, hjπ, hjrange⟩ := exists_openImmersion_lift (normalizedBlowUp ℐ hI) ι
  obtain ⟨w, hw⟩ := hjrange D.genericPoint hηU
  haveI := hjopen
  have hjapp : ∀ s, j.appTop.hom ((normalizedBlowUp ℐ hI).appTop.hom s) = ι.appTop.hom s := by
    intro s
    rw [← hjπ, Scheme.Hom.comp_appTop]
    rfl
  have hιapp : ∀ c : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      ι.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k
        (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom (c : AddMonoidAlgebra k M) := by
    intro c
    have := congr_arg (fun h => h.hom c) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom))
    exact this.symm
  have htb : (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom
      (b : AddMonoidAlgebra k M) ≠ 0 := by
    intro h
    have h2 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).hom.hom h
    rw [map_zero] at h2
    simp at h2
    exact hb h2
  obtain ⟨u, hu, hmul, hne⟩ := exists_isUnit_germ_mul_eq j w D.genericPoint hw
    ((normalizedBlowUp ℐ hI).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k
        (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a))
    ((normalizedBlowUp ℐ hI).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k
        (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b))
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom (a : AddMonoidAlgebra k M))
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom (b : AddMonoidAlgebra k M))
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom
      (AddMonoidAlgebra.of' k M m))
    (by rw [hjapp, hιapp]) (by rw [hjapp, hιapp])
    ((isUnit_of'_character (k := k) m).map _) (by rw [← map_mul, ← hab]) htb
  exact ord_eq_zero_of_germ_mul_eq D _ _ u hu hne hmul φ hφ

end MMP

end
