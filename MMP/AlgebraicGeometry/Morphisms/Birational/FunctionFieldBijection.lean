module

public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Bijections of function fields: differentials, top forms and dimension

An isomorphism of `k`-algebras `e : R ≃ₐ[k] R'` carries differentials to differentials: if the
`d v_i` are linearly independent in `Ω_{R/k}`, or span it, then so do, or so span, the
`d (e v_i)` in `Ω_{R'/k}`. Along a bijective map of fields `K → L` over `k`, the induced map of
top forms `Ω^d_{K/k} → Ω^d_{L/k}` is surjective, hence (with
`MMP.Mori.topFormsMap_injective_of_bijective`) bijective.

Geometrically, a dominant morphism `f : Y ⟶ X` of integral schemes locally of finite type over a
field `k` with `f^* : k(X) → k(Y)` bijective preserves the dimension, as both dimensions are the
transcendence degree of the common function field. If `p : A ⟶ X` and `q : A ⟶ Y` induce
bijections of function fields and a morphism `m : Spec k(X) ⟶ Y` is `q` at the generic point of
`A`, then `m` is `Spec θ` followed by the generic point of `Y` for the bijection
`θ = (p^*)⁻¹ ∘ q^* : k(Y) → k(X)`.

## Main results

* `KaehlerDifferential.linearIndependent_D_algEquiv`,
  `KaehlerDifferential.span_range_D_algEquiv_eq_top`: transport of linearly independent and of
  spanning families of differentials along an isomorphism of algebras.
* `MMP.Mori.topFormsMap_surjective_of_bijective`: along a bijection of fields `K → L`, the map
  `Ω^d_{K/k} → Ω^d_{L/k}` is surjective.
* `MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective`: `dim Y = dim X` when `f^*` is
  bijective.
* `MMP.Mori.exists_functionField_ringHom_of_spec_comp_eq`: the bijection `θ : k(Y) → k(X)`
  through which `m : Spec k(X) ⟶ Y` factors.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace KaehlerDifferential

variable {k R R' ι : Type*} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']

/-- An isomorphism of `k`-algebras `e : R ≃ₐ[k] R'` carries a linearly independent family of
differentials `d v_i` in `Ω_{R/k}` to a linearly independent family `d (e v_i)` in `Ω_{R'/k}`. -/
theorem linearIndependent_D_algEquiv (e : R ≃ₐ[k] R') {v : ι → R}
    (hli : LinearIndependent R fun i => D k R (v i)) :
    LinearIndependent R' fun i => D k R' (e (v i)) := by
  letI : Algebra R' R := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower k R' R := IsScalarTower.of_algebraMap_eq fun c => (e.symm.commutes c).symm
  have hD : ∀ a, map k k R' R (D k R' a) = D k R (e.symm a) := map_D k k R' R
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i hi
  have h1 := congrArg (map k k R' R) hg
  simp only [map_sum, map_smul, hD, map_zero, e.symm_apply_apply] at h1
  have h2 : ∑ j ∈ s, e.symm (g j) • D k R (v j) = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul R (g j) (D k R (v j))]
    rfl
  simpa using hli s (fun j => e.symm (g j)) h2 i hi

/-- An isomorphism of `k`-algebras `e : R ≃ₐ[k] R'` carries a family of differentials `d v_i`
spanning `Ω_{R/k}` to a family `d (e v_i)` spanning `Ω_{R'/k}`. -/
theorem span_range_D_algEquiv_eq_top (e : R ≃ₐ[k] R') {v : ι → R}
    (hsp : Submodule.span R (Set.range fun i => D k R (v i)) = ⊤) :
    Submodule.span R' (Set.range fun i => D k R' (e (v i))) = ⊤ := by
  letI : Algebra R R' := e.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  have hD : ∀ a, map k k R R' (D k R a) = D k R' (e a) := map_D k k R R'
  set N := Submodule.span R' (Set.range fun i => D k R' (e (v i)))
  have hle : Submodule.span R (Set.range fun i => D k R (v i)) ≤
      Submodule.comap (map k k R R') (N.restrictScalars R) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change map k k R R' (D k R (v i)) ∈ N
    rw [hD]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [eq_top_iff, ← span_range_derivation k R', Submodule.span_le]
  rintro _ ⟨a', rfl⟩
  have := hle (hsp ▸ Submodule.mem_top : D k R (e.symm a') ∈ _)
  change map k k R R' (D k R (e.symm a')) ∈ N at this
  rwa [hD, e.apply_symm_apply] at this

end KaehlerDifferential

namespace MMP.Mori

/-- Along a bijective map of fields over `k`, `Ω^d_{K/k} ⟶ Ω^d_{L/k}` is surjective. -/
theorem topFormsMap_surjective_of_bijective {k : Type*} [CommRing k] {K L : Type*}
    [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (h : Function.Bijective (algebraMap K L)) (d : ℕ) :
    Function.Surjective (topFormsMap k K L d) := by
  let e := RingEquiv.ofBijective (algebraMap K L) h
  let : Algebra L K := e.symm.toRingHom.toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = e.symm (algebraMap k L c)
    rw [IsScalarTower.algebraMap_apply k K L]
    exact (e.symm_apply_apply _).symm
  have : IsScalarTower L K L := IsScalarTower.of_algebraMap_eq fun c =>
    (e.apply_symm_apply c).symm
  refine fun x => ⟨topFormsMap k L K d x, ?_⟩
  rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp]
  exact topFormsMap_eq_self (k := k) (RingHom.id L) (fun _ => rfl) x

/-- A dominant morphism of integral schemes locally of finite type over `k` inducing a bijection
of function fields preserves the dimension. -/
theorem topologicalKrullDim_eq_of_functionFieldMap_bijective {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hb : Function.Bijective (functionFieldMap f)) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  rw [← toENat_trdeg_functionField (sX := f ≫ sX), ← toENat_trdeg_functionField (sX := sX),
    trdeg_functionField_eq_of_bijective sX f hb]

/-- Let `p : A ⟶ X` and `q : A ⟶ Y` be dominant morphisms of integral schemes inducing
bijections of function fields, and `m : Spec k(X) ⟶ Y` a morphism which is `q` at the generic
point of `A` (`Spec p^* ≫ m = η_A ≫ q`). Then `θ = (p^*)⁻¹ ∘ q^* : k(Y) → k(X)` is a bijection
with `p^* ∘ θ = q^*` and `m = Spec θ ≫ η_Y`. -/
theorem exists_functionField_ringHom_of_spec_comp_eq {X Y A : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsIntegral A] (m : Spec X.functionField ⟶ Y) (p : A ⟶ X) (q : A ⟶ Y)
    [IsDominant p] [IsDominant q] (hp : Function.Bijective (functionFieldMap p))
    (hq : Function.Bijective (functionFieldMap q))
    (hA : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ m =
      A.fromSpecStalk (genericPoint A) ≫ q) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      (functionFieldMap p).comp θ = functionFieldMap q ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = m := by
  let ep := RingEquiv.ofBijective (functionFieldMap p) hp
  let θ : Y.functionField →+* X.functionField := ep.symm.toRingHom.comp (functionFieldMap q)
  have hθ : (functionFieldMap p).comp θ = functionFieldMap q :=
    RingHom.ext fun _ => ep.apply_symm_apply _
  have : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hp
  refine ⟨θ, ep.symm.bijective.comp hq, hθ, ?_⟩
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))), hA, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ]
  exact functionFieldMap_fromSpecStalk q

end MMP.Mori
