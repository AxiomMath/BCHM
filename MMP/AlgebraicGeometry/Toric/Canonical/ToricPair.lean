module
public import MMP.AlgebraicGeometry.Toric.CharacterDivisor
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor

/-!
# Toric pairs

For a strictly convex rational polyhedral cone `σ` in `N_ℝ`, where `N` is a lattice with dual
lattice `M`, and for `m ∈ M_ℚ`, the `ℚ`-divisor `Δ = ∑_ρ (1 - ⟨m, v_ρ⟩) D_ρ` on the affine toric
variety `X_σ` (`affineToricVariety`) forms a pair `(X_σ, Δ)` (`Mori.IsPair`). Here `ρ` runs over
the rays of `σ`, `v_ρ` is the primitive generator of `ρ`, and `D_ρ` is the toric divisor of `ρ`
(`toricDivisor`). The divisor `K + Δ`, with `K = -∑_ρ D_ρ` canonical, is `ℚ`-Cartier, a multiple
of it being the principal divisor of a character.

## Main results

* `PointedCone.IsRationalPolyhedral.isPair_sum_toricDivisor`: the `ℚ`-divisor whose coefficient
  at a prime divisor `E` of `X_σ` is the sum of `1 - ⟨m, v_ρ⟩` over the rays `ρ` of `σ` with
  `D_ρ = E` exists, and `(X_σ, Δ)` is a pair.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary field `k`, and `ℝ` by a linearly ordered
field `𝕜`; the lattice `N` is free of finite rank over `ℤ`, and `M` is identified with its dual
through the perfect pairing `p`. The field `k` and the group `M` lie in one universe, so that
`X_σ` and `Spec k` are schemes in the same universe; the structure morphism `X_σ ⟶ Spec k` is
`Spec.map` of the algebra map `k → k[P_σ]` into the semigroup algebra of the monoid
`P_σ = σ^∨ ∩ M`.

Since `N` is free of finite rank, `M_ℚ = ℚ ⊗ M` is the group `Hom_ℤ(N, ℚ)` of `ℚ`-valued linear
forms on `N`; accordingly `m` is a linear map `N →ₗ[ℤ] ℚ` and `⟨m, v⟩ = m v`.

The divisor `Δ` is described by its coefficients: at a prime divisor `E` its coefficient is the
sum of `1 - ⟨m, v_ρ⟩` over the pairs `(ρ, v_ρ)` of a ray `ρ` of `σ` with primitive generator
`v_ρ` whose toric divisor `D_ρ = toricDivisor k 𝕜 p σ ρ` is the ideal sheaf of `E`. The theorem
`PointedCone.IsRationalPolyhedral.isPair_sum_toricDivisor` asserts that a `ℚ`-divisor with these
coefficients exists and forms a pair with `X_σ`.

The predicate `Mori.IsPair` is defined on locally Noetherian normal schemes, so the normality and
local Noetherianity of `X_σ` are instance arguments; both hold for the affine toric variety of a
cone over a field.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.4
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u

section Aux

/-- The data `(ρ, v)` of a ray `ρ` of `σ` with primitive generator `v` whose toric divisor is the
ideal sheaf of `E`. -/
private abbrev RayDatum (k : Type u) [Field k] (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N) : Prop :=
  PointedCone.IsRayOf p ρ σ ∧
    TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) ∧
    ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
    E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))

variable {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
  {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

include p in
private theorem free_finite_of_perf : Module.Free ℤ M ∧ Module.Finite ℤ M :=
  ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

include p in
private theorem isAddTorsionFree_of_perf : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_finite_of_perf p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- A sum over the pairs `(ρ, v)` attached to `E` is the value at the unique such pair. -/
private theorem finsum_rayDatum_eq {G : Type*} [AddCommMonoid G]
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N} (h : RayDatum k 𝕜 p σ E ρ v) (f : N → G) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N) (_ : RayDatum k 𝕜 p σ E ρ' v'),
      f v' = f v := by
  classical
  haveI : Module.Finite ℤ M := (free_finite_of_perf p).2
  obtain ⟨hρ, hv, hρv, hE⟩ := h
  have huniq : ∀ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N),
      RayDatum k 𝕜 p σ E ρ' v' → ρ' = ρ ∧ v' = v := by
    rintro ρ' v' ⟨hρ', hv', hρv', hE'⟩
    have hρρ' : ρ' = ρ := by
      by_contra hne
      exact (PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor k hσ p hρ' hρ hne)
        (hE'.symm.trans hE)
    subst hρρ'
    exact ⟨rfl, (PointedCone.IsRayOf.existsUnique_primitive_generator (p := p) hσ hσs
      hρ').unique ⟨hv', hρv'⟩ ⟨hv, hρv⟩⟩
  rw [finsum_eq_single _ ρ]
  · rw [finsum_eq_single _ v]
    · rw [finsum_eq_dif, dif_pos ⟨hρ, hv, hρv, hE⟩]
    · intro v' hv'
      rw [finsum_eq_dif, dif_neg fun hc => hv' (huniq ρ v' hc).2]
  · intro ρ' hρ'
    refine finsum_eq_zero_of_forall_eq_zero fun v' => ?_
    rw [finsum_eq_dif, dif_neg fun hc => hρ' (huniq ρ' v' hc).1]

/-- If no pair `(ρ, v)` is attached to `E`, the sum over such pairs vanishes. -/
private theorem finsum_rayDatum_eq_zero {G : Type*} [AddCommMonoid G]
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (h : ¬ ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v)
    (f : N → G) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v' : N) (_ : RayDatum k 𝕜 p σ E ρ' v'),
      f v' = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun ρ' => finsum_eq_zero_of_forall_eq_zero fun v' => ?_
  rw [finsum_eq_dif, dif_neg fun hc => h ⟨ρ', v', hc⟩]

/-- The number of rays whose toric divisor is `E`, when some pair `(ρ, v)` is attached to `E`. -/
private theorem finsum_ray_eq_one
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {v : N} (h : RayDatum k 𝕜 p σ E ρ v) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
      (_ : PointedCone.IsRayOf p ρ' σ ∧
        E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
      (1 : ℤ) = 1 := by
  classical
  haveI : Module.Finite ℤ M := (free_finite_of_perf p).2
  obtain ⟨hρ, hv, hρv, hE⟩ := h
  rw [finsum_eq_single _ ρ]
  · rw [finsum_eq_dif, dif_pos ⟨hρ, hE⟩]
  · intro ρ' hρ'
    rw [finsum_eq_dif, dif_neg]
    rintro ⟨hρ'r, hE'⟩
    exact (PointedCone.IsRationalPolyhedral.toricDivisor_ne_toricDivisor k hσ p hρ'r hρ hρ')
      (hE'.symm.trans hE)

/-- The number of rays whose toric divisor is `E` vanishes if no pair `(ρ, v)` is attached to
`E`. -/
private theorem finsum_ray_eq_zero
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (h : ¬ ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v) :
    ∑ᶠ (ρ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
      (_ : PointedCone.IsRayOf p ρ' σ ∧
        E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ' : Set (𝕜 ⊗[ℤ] N))),
      (1 : ℤ) = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun ρ' => ?_
  rw [finsum_eq_dif, dif_neg]
  rintro ⟨hρ', hE'⟩
  obtain ⟨v, hv, hρv⟩ := (PointedCone.IsRayOf.existsUnique_primitive_generator
    (p := p) hσ hσs hρ').exists
  exact h ⟨ρ', v, hρ', hv, hρv, hE'⟩

include p in
/-- A `ℚ`-valued linear form on `N` has a positive integral multiple of the form `p m'`. -/
private theorem exists_nat_pos_eq_perfPairing (m : N →ₗ[ℤ] ℚ) :
    ∃ (r : ℕ) (m' : M), 0 < r ∧ ∀ v : N, ((p m' v : ℤ) : ℚ) = r * m v := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  let r : ℕ := ∏ i, (m (b i)).den
  have hr : 0 < r := Finset.prod_pos (fun i _ => (m (b i)).den_pos)
  have hz : ∀ i, ∃ z : ℤ, (r : ℚ) * m (b i) = z := by
    intro i
    obtain ⟨t, ht⟩ : (m (b i)).den ∣ r := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨t * (m (b i)).num, ?_⟩
    rw [ht, Nat.cast_mul, mul_comm ((m (b i)).den : ℚ) t, mul_assoc, Rat.den_mul_eq_num]
    push_cast
    ring
  choose z hz using hz
  let g : N →ₗ[ℤ] ℤ := b.constr ℤ z
  obtain ⟨m', hm'⟩ := (LinearMap.IsPerfPair.bijective_left p).2 g
  refine ⟨r, m', hr, fun v => ?_⟩
  have key : ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ g) = ((r : ℤ) • m) := by
    refine b.ext fun i => ?_
    simp [g, hz]
  have := congrArg (fun L : N →ₗ[ℤ] ℚ => L v) key
  simpa [hm'] using this

/-- A nonzero global section of an integral scheme is a unit rational function. -/
private theorem isUnit_rationalFunctions_germ {X : Scheme.{u}} [IsIntegral X] {x : Γ(X, ⊤)}
    (hx : x ≠ 0) :
    IsUnit (Mori.rationalFunctionsPresheafTopEquiv X
      (((Mori.toRationalFunctionsPresheaf X).app (Opposite.op ⊤)).hom x)) := by
  rw [Pi.isUnit_iff]
  intro Z
  have hf := Mori.RationalFunctions.isField_stalk X Z
  have hne : (X.presheaf.germ ⊤ (Mori.componentGenericPoint X Z) trivial) x ≠ 0 := by
    intro h
    apply hx
    apply germ_injective_of_isIntegral (X := X) (U := ⊤) (Mori.componentGenericPoint X Z) trivial
    rw [h, map_zero]
  obtain ⟨y, hy⟩ := hf.mul_inv_cancel hne
  exact IsUnit.of_mul_eq_one y hy

private lemma unit_mul_unit_inv_mul {R : Type*} [CommRing R] {x y : R} (hx : IsUnit x)
    (hy : IsUnit y) : ((hx.unit * hy.unit⁻¹ : Rˣ) : R) * y = x := by
  calc ((hx.unit * hy.unit⁻¹ : Rˣ) : R) * y
      = (hx.unit : R) * (((hy.unit⁻¹ : Rˣ) : R) * (hy.unit : R)) := by
        rw [Units.val_mul, mul_assoc, hy.unit_spec]
    _ = x := by rw [Units.inv_mul, mul_one, hx.unit_spec]

private lemma single_mem_supportedSubalgebra' {S : AddSubmonoid M} {m : M} (hm : m ∈ S) (c : k) :
    (AddMonoidAlgebra.single m c : AddMonoidAlgebra k M) ∈ supportedSubalgebra k S := by
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

/-- The character `χ^{m₀}` is a unit `φ` of `K(X_σ)` with `φ · b = a` for nonzero `a, b ∈ k[P_σ]`
with `a = χ^{m₀} b`. -/
private theorem exists_unit_character (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))] (m₀ : M) :
    ∃ (a b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))), b ≠ 0 ∧
      (a : AddMonoidAlgebra k M) = AddMonoidAlgebra.of' k M m₀ * b ∧
      ∃ φ : (Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))ˣ,
        (φ : Mori.RationalFunctions (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) *
          Mori.rationalFunctionsPresheafTopEquiv _
            (((Mori.toRationalFunctionsPresheaf _).app (Opposite.op ⊤)).hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom b)) =
        Mori.rationalFunctionsPresheafTopEquiv _
            (((Mori.toRationalFunctionsPresheaf _).app (Opposite.op ⊤)).hom
              ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
                (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom a)) := by
  classical
  obtain ⟨m₁, hm₁, m₂, hm₂, hsub⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs m₀
  have hunit : ∀ m : M, IsUnit (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M) := by
    intro m
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-m) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def]
  let a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.single m₁ 1, single_mem_supportedSubalgebra' hm₁ 1⟩
  let b : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.single m₂ 1, single_mem_supportedSubalgebra' hm₂ 1⟩
  have hne : ∀ m : M, (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M) ≠ 0 :=
    fun m => (hunit m).ne_zero
  have hU : ∀ g : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))), g ≠ 0 →
      IsUnit (Mori.rationalFunctionsPresheafTopEquiv
        (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
        (((Mori.toRationalFunctionsPresheaf
          (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).app (Opposite.op ⊤)).hom
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom g))) := by
    intro g hg
    refine isUnit_rationalFunctions_germ (fun h => hg ?_)
    simpa using congrArg (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).hom.hom h
  have ha0 : a ≠ 0 := fun h => hne m₁ (congrArg Subtype.val h)
  have hb0 : b ≠ 0 := fun h => hne m₂ (congrArg Subtype.val h)
  refine ⟨a, b, hb0, ?_, (hU a ha0).unit * (hU b hb0).unit⁻¹, ?_⟩
  · show (AddMonoidAlgebra.single m₁ (1 : k) : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.of' k M m₀ * AddMonoidAlgebra.single m₂ 1
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    rw [← hsub]
    abel
  · exact unit_mul_unit_inv_mul (hU a ha0) (hU b hb0)

private theorem coeff_eq_smul_add
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (m : N →ₗ[ℤ] ℚ) (m' : M) (r : ℕ) (hm' : ∀ v : N, ((p m' v : ℤ) : ℚ) = r * m v) (κ : ℤ)
    (h₁ : (∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v) → κ = -1)
    (h₀ : (¬ ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v) → κ = 0) :
    ((∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N) (_ : RayDatum k 𝕜 p σ E ρ v),
        p (-m') v : ℤ) : ℚ) =
      (r : ℤ) • ((κ : ℚ) + ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
        (_ : RayDatum k 𝕜 p σ E ρ v), (1 - m v)) := by
  classical
  by_cases hd : ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v
  · obtain ⟨ρ, v, hrv⟩ := hd
    rw [finsum_rayDatum_eq p hσ hσs E hrv (fun v => p (-m') v), h₁ ⟨ρ, v, hrv⟩,
      finsum_rayDatum_eq p hσ hσs E hrv (fun v => 1 - m v)]
    simp only [map_neg, LinearMap.neg_apply, Int.cast_neg, zsmul_eq_mul, Int.cast_natCast,
      hm' v]
    push_cast
    ring
  · rw [finsum_rayDatum_eq_zero p E hd, h₀ hd, finsum_rayDatum_eq_zero p E hd]
    simp

end Aux

/-- **Toric pairs.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly convex rational polyhedral cone, where `N`
is a lattice with dual `M` under the perfect pairing `p`, let `k` be a field and let
`m ∈ M_ℚ = Hom(N, ℚ)`. Then `Δ = ∑_{ρ ∈ σ(1)} (1 - ⟨m, v_ρ⟩) D_ρ` is a `ℚ`-divisor on the affine
toric variety `X_σ = Spec k[P_σ]` and `(X_σ, Δ)` is a pair: there is a `ℚ`-divisor whose
coefficient at every prime divisor `E` is the sum of `1 - m v_ρ` over the rays `ρ` of `σ`, with
primitive generator `v_ρ`, whose toric divisor `D_ρ` is `E`, and it forms a pair with `X_σ`. -/
@[mmp "lem_tsr_res_toric_pair"]
public theorem PointedCone.IsRationalPolyhedral.isPair_sum_toricDivisor
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (m : N →ₗ[ℤ] ℚ) :
    ∃ Δ : Mori.QDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      (∀ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        Δ.coeff E = ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N)
          (_ : PointedCone.IsRayOf p ρ σ ∧
            TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) =
              Set.range (fun n : ℕ => n • v) ∧
            ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} ∧
            E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
          (1 - m v)) ∧
      Mori.IsPair
        (Spec.map (CommRingCat.ofHom
          (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
        Δ := by
  classical
  obtain ⟨hMfree, hMfin⟩ := free_finite_of_perf p
  haveI := hMfree
  haveI := hMfin
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_perf p
  haveI hvar := isVariety_affineToricVariety (k := k) p hσ
  haveI : IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := hvar.toIsIntegral
  obtain ⟨K, hKc, hK⟩ :=
    PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor (k := k) p hσ hσs
  have hK1 : ∀ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      (∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v) →
        K.coeff E = -1 := by
    rintro E ⟨ρ, v, hd⟩
    rw [hKc E, finsum_ray_eq_one p hσ E hd]
  have hK0 : ∀ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      (¬ ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v) →
        K.coeff E = 0 := by
    intro E hd
    rw [hKc E, finsum_ray_eq_zero p hσ hσs E hd, neg_zero]
  let c : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) → ℚ := fun E =>
    ∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N) (_ : RayDatum k 𝕜 p σ E ρ v), (1 - m v)
  have hfin : (Function.support c).Finite := by
    refine K.support.finite_toSet.subset fun E hE => ?_
    by_contra hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hn
    by_cases hd : ∃ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), RayDatum k 𝕜 p σ E ρ v
    · have h1 := hK1 E hd
      rw [Mori.DivisorWithCoeffs.coeff_apply, hn] at h1
      exact absurd h1 (by norm_num)
    · exact hE (finsum_rayDatum_eq_zero p E hd _)
  refine ⟨Finsupp.ofSupportFinite c hfin, fun E => ?_, ?_⟩
  · rw [Mori.DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe]
  obtain ⟨r, m', hr, hm'⟩ := exists_nat_pos_eq_perfPairing p m
  obtain ⟨a, b, hb, hab, φ, hφ⟩ := exists_unit_character (k := k) p hσ hσs (-m')
  refine Mori.isPair_of_isCanonicalDivisor ⟨hvar, inferInstance⟩ hK ?_
  refine ⟨(r : ℤ), by exact_mod_cast hr.ne', Mori.principalDivisor φ, ?_,
    Mori.Divisor.isCartier_principalDivisor φ⟩
  refine Mori.DivisorWithCoeffs.ext' fun E => ?_
  have hP := PointedCone.IsRationalPolyhedral.coeff_principalDivisor_character p hσ hσs (-m') a b
    hb hab φ hφ E
  rw [Mori.Divisor.coeff_toQDivisor, Mori.DivisorWithCoeffs.coeff_smul,
    Mori.DivisorWithCoeffs.coeff_add, Mori.Divisor.coeff_toQDivisor, hP,
    Mori.DivisorWithCoeffs.coeff_apply (Finsupp.ofSupportFinite c hfin) E,
    Finsupp.ofSupportFinite_coe]
  exact coeff_eq_smul_add p hσ hσs E m m' r hm' _ (hK1 E) (hK0 E)

end MMP

end
