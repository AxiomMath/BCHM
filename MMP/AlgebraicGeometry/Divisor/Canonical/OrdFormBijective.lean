module

public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible

/-!
# Orders of forms along bijections of local rings

Let `k` be a commutative ring, `A ⊆ K` and `A' ⊆ K'` rings with fraction fields, and suppose
that `A → A'` and `K → K'` are bijective and compatible. Then top forms over `K` and top forms
over `K'` are identified, `Ω^d_{A/k}` has a generator exactly when `Ω^d_{A'/k}` has one, and the
order of a rational pluricanonical form along `A` (for a valuation `v` on `K`) equals the order of
its pull-back along `A'` (for a valuation `v'` on `K'` with `v' ∘ (K → K') = v`). No hypothesis
on `k` is needed.

Geometrically, if `f : Y ⟶ X` is a dominant morphism of normal integral schemes over a field `k`
that is birational (`f^* : k(X) → k(Y)` bijective), `F ⊆ Y` and `P ⊆ X` are prime divisors with
`f(η_F) = η_P`, and `f^♯ : 𝒪_{X,P} ⟶ 𝒪_{Y,F}` is an isomorphism, then `ord_F(f^*τ) = ord_P(τ)`
for every rational pluricanonical form `τ` on `X`.

## Main results

* `IsLocalization.bot_of_bijective`: a bijective algebra map is a localization at `⊥`.
* `MMP.Mori.topFormsMap_injective_of_bijective`: along a bijection of fields `K → L`, the map
  `Ω^d_{K/k} → Ω^d_{L/k}` is injective.
* `MMP.Mori.IsPullbackGenerator.of_bijective`: along a bijection of fields, every generator of
  `Ω^d_{K/k}` is a pull-back generator.
* `MMP.Mori.exists_generator_iff_of_bijective`: `Ω^d_{A/k}` has a generator with nonzero image in
  `Ω^d_{K/k}` if and only if `Ω^d_{A'/k}` has one with nonzero image in `Ω^d_{K'/k}`.
* `MMP.Mori.ordAt_pullbackForms_eq_of_bijective`: `ordAt A' v' (u^* τ) = ordAt A v τ`.
* `MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso`:
  `ord_F(f^*τ) = ord_P(τ)`, over an arbitrary field.

## Implementation notes

`MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso` proves the geometric statement over
a perfect field, where `Ω^d_{𝒪_{X,P}/k}` is known to have a generator. Here the existence of a
generator is transported along the isomorphism of local rings instead, and when there is none
both orders are `0` by definition of `MMP.Mori.ordAt`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- A bijective algebra map is a localization at the trivial submonoid. -/
theorem IsLocalization.bot_of_bijective {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (h : Function.Bijective (algebraMap R S)) :
    IsLocalization (⊥ : Submonoid R) S :=
  of_le_isUnit_of_bijective (by rw [Algebra.algebraMapSubmonoid, Submonoid.map_bot]; exact bot_le)
    h

namespace MMP.Mori

section Field

variable {k : Type*} [CommRing k] {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L]

/-- Along a bijective map of fields over `k`, `Ω^d_{K/k} ⟶ Ω^d_{L/k}` is injective. -/
theorem topFormsMap_injective_of_bijective (h : Function.Bijective (algebraMap K L)) (d : ℕ) :
    Function.Injective (topFormsMap k K L d) := by
  let e := RingEquiv.ofBijective (algebraMap K L) h
  let : Algebra L K := e.symm.toRingHom.toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = e.symm (algebraMap k L c)
    rw [IsScalarTower.algebraMap_apply k K L]
    exact (e.symm_apply_apply _).symm
  have : IsScalarTower K L K := IsScalarTower.of_algebraMap_eq fun c =>
    (e.symm_apply_apply c).symm
  intro x y hxy
  have h1 := congrArg (topFormsMap k L K d) hxy
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp,
    MMP.Threefold.Mori.Helpers.topFormsMap_comp] at h1
  have hid := topFormsMap_eq_self (k := k) (RingHom.id K) (fun _ => rfl) (d := d)
  rwa [hid, hid] at h1

/-- Along a bijective map of fields `K → L`, a generator of `Ω^d_{K/k}` is a pull-back
generator. -/
theorem IsPullbackGenerator.of_bijective (h : Function.Bijective (algebraMap K L)) {d : ℕ}
    {ω : ⋀[K]^d Ω[K⁄k]} (hω : Submodule.span K {ω} = ⊤) (h0 : ω ≠ 0) :
    IsPullbackGenerator L ω :=
  have := IsLocalization.bot_of_bijective h
  ⟨hω, span_singleton_topFormsMap ⊥ hω, fun h1 =>
    h0 (topFormsMap_injective_of_bijective h d (h1.trans (map_zero _).symm))⟩

end Field

section Generator

variable {k : Type*} [CommRing k] {d : ℕ}
variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra k A]
  [Algebra k B] [Algebra k K] [Algebra k L] [Algebra A K] [Algebra B L] [Algebra A B]
  [Algebra K L] [Algebra A L] [IsScalarTower k A K] [IsScalarTower k B L] [IsScalarTower k A B]
  [IsScalarTower k K L] [IsScalarTower k A L] [IsScalarTower A B L] [IsScalarTower A K L]

/-- A generator of `Ω^d_{A/k}` with nonzero image in `Ω^d_{K/k}` is carried, along bijective
maps `A ⟶ B` and `K ⟶ L`, to a generator of `Ω^d_{B/k}` with nonzero image in `Ω^d_{L/k}`. -/
private theorem exists_generator_of_bijective (hAB : Function.Bijective (algebraMap A B))
    (hKL : Function.Bijective (algebraMap K L))
    (h : ∃ σ : ⋀[A]^d Ω[A⁄k], Submodule.span A {σ} = ⊤ ∧ topFormsMap k A K d σ ≠ 0) :
    ∃ σ : ⋀[B]^d Ω[B⁄k], Submodule.span B {σ} = ⊤ ∧ topFormsMap k B L d σ ≠ 0 := by
  obtain ⟨σ, hσ, h0⟩ := h
  have := IsLocalization.bot_of_bijective hAB
  refine ⟨topFormsMap k A B d σ, span_singleton_topFormsMap ⊥ hσ, ?_⟩
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp,
    ← MMP.Threefold.Mori.Helpers.topFormsMap_comp (B := K) (C := L)]
  exact fun h1 => h0 (topFormsMap_injective_of_bijective hKL d (h1.trans (map_zero _).symm))

/-- Along compatible bijective maps `A ⟶ B` and `K ⟶ L`, `Ω^d_{A/k}` has a generator with
nonzero image in `Ω^d_{K/k}` if and only if `Ω^d_{B/k}` has one with nonzero image in
`Ω^d_{L/k}`. -/
theorem exists_generator_iff_of_bijective (hAB : Function.Bijective (algebraMap A B))
    (hKL : Function.Bijective (algebraMap K L)) :
    (∃ σ : ⋀[A]^d Ω[A⁄k], Submodule.span A {σ} = ⊤ ∧ topFormsMap k A K d σ ≠ 0) ↔
      ∃ σ : ⋀[B]^d Ω[B⁄k], Submodule.span B {σ} = ⊤ ∧ topFormsMap k B L d σ ≠ 0 := by
  refine ⟨exists_generator_of_bijective hAB hKL, fun h => ?_⟩
  -- transport back along the inverse bijections `B ⟶ A` and `L ⟶ K`
  let eA := RingEquiv.ofBijective (algebraMap A B) hAB
  let eK := RingEquiv.ofBijective (algebraMap K L) hKL
  let : Algebra B A := eA.symm.toRingHom.toAlgebra
  let : Algebra L K := eK.symm.toRingHom.toAlgebra
  let : Algebra B K := ((algebraMap A K).comp (algebraMap B A)).toAlgebra
  have hA : ∀ c : k, algebraMap k A c = eA.symm (algebraMap k B c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k A B]
    exact (eA.symm_apply_apply _).symm
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq hA
  have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = eK.symm (algebraMap k L c)
    rw [IsScalarTower.algebraMap_apply k K L]
    exact (eK.symm_apply_apply _).symm
  have : IsScalarTower B A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap A K (eA.symm (algebraMap k B c))
    rw [← hA, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower B L K := IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap A K (eA.symm b) = eK.symm (algebraMap B L b)
    apply eK.injective
    change algebraMap K L (algebraMap A K (eA.symm b)) = eK (eK.symm _)
    rw [RingEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B L]
    exact congrArg _ (eA.apply_symm_apply b)
  exact exists_generator_of_bijective (A := B) (B := A) (K := L) (L := K)
    eA.symm.bijective eK.symm.bijective h

end Generator

section Order

variable {k : Type*} [CommRing k] {d : ℕ} {m : ℤ}
variable {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A K]
  [IsScalarTower k A K] [IsFractionRing A K] [Algebra A' K'] [IsScalarTower k A' K']
  [IsFractionRing A' K'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A K']
  [IsScalarTower A A' K'] [IsScalarTower A K K'] [IsScalarTower k A K']

/-- The order of a form is invariant under compatible bijective maps `A ⟶ A'`, `K ⟶ K'` and
valuations `v' ∘ (K → K') = v`, with no hypothesis on `k`: if `Ω^d_{A/k}` has a generator, its
image is a pull-back generator and the orders agree by
`MMP.Threefold.Mori.Helpers.ordAt_pullbackForms_eq`; otherwise neither `Ω^d_{A/k}` nor
`Ω^d_{A'/k}` has one and both orders are `0`. -/
theorem ordAt_pullbackForms_eq_of_bijective (hbij : Function.Bijective (algebraMap A A'))
    (hbijK : Function.Bijective (algebraMap K K'))
    {v : K → ℤ} {v' : K' → ℤ}
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hunit : ∀ a : A, IsUnit a → v (algebraMap A K a) = 0)
    (hmul' : ∀ x y : K', x ≠ 0 → y ≠ 0 → v' (x * y) = v' x + v' y)
    (hunit' : ∀ a : A', IsUnit a → v' (algebraMap A' K' a) = 0)
    (hvv : ∀ x, v' (algebraMap K K' x) = v x) (τ : PluriForms k K d m) :
    ordAt A' v' (pullbackForms (K' := K') m τ) = ordAt A v τ := by
  classical
  by_cases h : ∃ σ : ⋀[A]^d Ω[A⁄k], Submodule.span A {σ} = ⊤ ∧ topFormsMap k A K d σ ≠ 0
  · obtain ⟨σ, hσ, h0⟩ := h
    exact MMP.Threefold.Mori.Helpers.ordAt_pullbackForms_eq hbij hmul hunit hmul' hunit' hvv hσ
      (.of_bijective hbijK (span_singleton_topFormsMap (nonZeroDivisors A) hσ) h0) τ
  · have h' := mt (exists_generator_iff_of_bijective hbij hbijK).mpr h
    simp only [ordAt, h, h', dite_false]

end Order

/-- **The order of a pulled-back form along a strict transform**, over any field. Let
`f : Y ⟶ X` be a dominant morphism of normal integral schemes over `k` with
`f^* : k(X) → k(Y)` bijective, and `F ⊆ Y`, `P ⊆ X` prime divisors with `f(η_F) = η_P` at which
`f^♯ : 𝒪_{X,P} ⟶ 𝒪_{Y,F}` is an isomorphism. Then `ord_F(f^*τ) = ord_P(τ)` for every rational
pluricanonical form `τ` on `X`. -/
theorem PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y] {sX : X ⟶ Spec (.of k)} (f : Y ⟶ X)
    [IsDominant f] (hbij : Function.Bijective (functionFieldMap f)) {d : ℕ}
    (F : PrimeDivisor Y) (P : PrimeDivisor X) (heq : f F.genericPoint = P.genericPoint)
    [IsIso (f.stalkMap F.genericPoint)] {m : ℤ} (τ : RationalPluriForms sX d m) :
    F.ordForm (pullbackRationalPluriForms sX f τ) = P.ordForm τ := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  let := stalkAlgebra sX P.genericPoint
  have := isScalarTower_stalk_functionField sX P.genericPoint
  let := stalkAlgebra (f ≫ sX) F.genericPoint
  have := isScalarTower_stalk_functionField (f ≫ sX) F.genericPoint
  have hsp : f F.genericPoint ⤳ P.genericPoint := heq ▸ specializes_rfl
  let φ : X.presheaf.stalk P.genericPoint ⟶ Y.presheaf.stalk F.genericPoint :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap F.genericPoint
  have := MMP.Positivity.isIso_stalkSpecializes_of_eq heq hsp
  let : Algebra P.localRing F.localRing := φ.hom.toAlgebra
  let : Algebra P.localRing Y.functionField :=
    ((algebraMap X.functionField Y.functionField).comp
      (algebraMap P.localRing X.functionField)).toAlgebra
  have : IsScalarTower P.localRing X.functionField Y.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P.localRing F.localRing Y.functionField := IsScalarTower.of_algebraMap_eq
    (MMP.Positivity.functionFieldMap_algebraMap_stalkSpecializes f hsp)
  have : IsScalarTower k P.localRing F.localRing := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sX).appTop ≫
          Y.presheaf.germ ⊤ F.genericPoint (Opens.mem_top _) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ P.genericPoint (Opens.mem_top _)) ≫ φ := by
      simp only [φ, Scheme.Hom.comp_appTop, Category.assoc,
        TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      rfl
    exact congrArg CommRingCat.Hom.hom h
  have : IsScalarTower k P.localRing Y.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply k X.functionField Y.functionField,
      IsScalarTower.algebraMap_apply k P.localRing X.functionField]
    rfl
  exact ordAt_pullbackForms_eq_of_bijective (k := k)
    ((ConcreteCategory.isIso_iff_bijective φ).mp inferInstance) hbij
    P.ord_mul_of_ne_zero (fun _ ha => P.ord_algebraMap_of_isUnit ha)
    F.ord_mul_of_ne_zero (fun _ ha => F.ord_algebraMap_of_isUnit ha)
    (fun x => MMP.Positivity.ord_functionFieldMap_of_isIso f F P heq x) τ

end MMP.Mori
