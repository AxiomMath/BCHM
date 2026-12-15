module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Residues pull back to strict transforms

Let `f : Y ⟶ X` be a birational morphism of normal varieties over a field `k`, `S` a prime
divisor of `X` with strict transform `T = f⁻¹_* S`, and `g = f|_T : T ⟶ S`. The morphism `f`
induces an isomorphism `𝒪_{X,ξ_S} ≅ 𝒪_{Y,ξ_T}` of the local rings at the generic points,
compatible with `f^* : k(X) → k(Y)` and with the isomorphism `g^* : k(S) → k(T)` of residue fields
induced by `g`. If `ρ = Res_S σ` is witnessed by `t, u, x₁, …, x_n` in the sense of
`IsTopFormResidue`, the images of `t, u, x₁, …, x_n` in `𝒪_{Y,ξ_T}` witness
`g^* ρ = Res_T (f^* σ)`.

## Main results

* `IsTopFormResidue.pullback_strictTransform`: if `ρ = Res_S σ` then `g^* ρ = Res_T (f^* σ)`.

## Implementation notes

The prime divisors `S` and `T` are integral schemes with morphisms `j_S : S ⟶ X` and `j_T : T ⟶ Y`
sending the generic points of `S` and `T` to the generic points of prime divisors `P` of `X` and
`Q` of `Y`, where `Q` is the strict transform: `f⁻¹_*(P) = Q`. The morphism `g : T ⟶ S` is any
dominant morphism with `g ≫ j_S = j_T ≫ f`. The pull-backs `f^* σ` and `g^* ρ` are the images of
`σ` and `ρ` under the maps of top forms induced by the extensions of function fields
`f^* : k(X) → k(Y)` and `g^* : k(S) → k(T)`. The `k`-structure of `T` used by the residue along
`j_T` is `j_T ≫ f ≫ s_X`, which equals `g ≫ j_S ≫ s_X` because `g ≫ j_S = j_T ≫ f`; so `g^*` is a
`k`-algebra map.

In [BCHM] the base field is `ℂ` and `f` is proper; `IsTopFormResidue.pullback_strictTransform`
allows an arbitrary field `k` and does not require `f` to be proper. Since `f⁻¹` is defined at the
generic point of `P` and sends the generic point of `P` to the generic point of `Q`, the local
rings `𝒪_{X,ξ_P}` and `𝒪_{Y,ξ_Q}` are identified by `f` for any birational morphism of varieties
over any field. The morphisms `j_S` and `j_T` need not be closed immersions, since a residue
depends only on the stalk maps of `j_S` and `j_T` at the generic points. Dominance of `g` is
assumed so that `g^*` is defined; the equation `g ≫ j_S = j_T ≫ f` and the conditions on generic
points already force `g` to send the generic point of `T` to the generic point of `S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3 (adjunction)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

open KaehlerDifferential in
/-- An isomorphism of `k`-algebras carries a family `v` of elements whose differentials `D v`
form a basis of the Kähler differentials to a family with the same property. -/
private theorem kaehlerBasis_transport {k R R' ι : Type*} [CommRing k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (e : R ≃ₐ[k] R') (v : ι → R)
    (hli : LinearIndependent R (fun i => D k R (v i)))
    (hsp : Submodule.span R (Set.range (fun i => D k R (v i))) = ⊤) :
    LinearIndependent R' (fun i => D k R' (e (v i))) ∧
      Submodule.span R' (Set.range (fun i => D k R' (e (v i)))) = ⊤ := by
  letI : Algebra R R' := e.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  letI : Algebra R' R := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower k R' R := IsScalarTower.of_algebraMap_eq fun c => (e.symm.commutes c).symm
  set L : Ω[R⁄k] →ₗ[R] Ω[R'⁄k] := KaehlerDifferential.map k k R R' with hL
  set L' : Ω[R'⁄k] →ₗ[R'] Ω[R⁄k] := KaehlerDifferential.map k k R' R with hL'
  have hLD : ∀ a, L (D k R a) = D k R' (e a) := fun a => KaehlerDifferential.map_D k k R R' a
  have hL'D : ∀ a, L' (D k R' a) = D k R (e.symm a) := fun a =>
    KaehlerDifferential.map_D k k R' R a
  constructor
  · rw [linearIndependent_iff'] at hli ⊢
    intro s g hg i hi
    have h1 := congrArg L' hg
    simp only [map_sum, map_smul, hL'D, map_zero, e.symm_apply_apply] at h1
    have h2 : ∑ j ∈ s, (e.symm (g j)) • D k R (v j) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← algebraMap_smul R (g j) (D k R (v j))]
      rfl
    have := hli s (fun j => e.symm (g j)) h2 i hi
    simpa using this
  · set N := Submodule.span R' (Set.range (fun i => D k R' (e (v i)))) with hN
    have h1 : ∀ m : Ω[R⁄k], L m ∈ N := by
      intro m
      have hm : m ∈ Submodule.span R (Set.range (fun i => D k R (v i))) :=
        hsp ▸ Submodule.mem_top
      have : Submodule.span R (Set.range (fun i => D k R (v i))) ≤
          Submodule.comap L (N.restrictScalars R) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change L (D k R (v i)) ∈ N
        rw [hLD]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact this hm
    have h2 : ∀ a' : R', D k R' a' ∈ N := by
      intro a'
      have := h1 (D k R (e.symm a'))
      rwa [hLD, e.apply_symm_apply] at this
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation k R', Submodule.span_le]
    rintro _ ⟨a', rfl⟩
    exact h2 a'

/-- The specialization map between the stalks at two equal points is an isomorphism. -/
private theorem isIso_stalkSpecializes_of_eq' {X : Scheme.{u}} {x x' : X} (h : x = x')
    (hsp : x ⤳ x') : IsIso (X.presheaf.stalkSpecializes hsp) := by
  rw [show X.presheaf.stalkSpecializes hsp = (X.presheaf.stalkCongr (Inseparable.of_eq h)).inv
    from rfl]
  infer_instance

/-- For the algebra structure `stalkFunctionFieldAlgebra` at the generic point, `algebraMap` from
the stalk at the generic point to the function field is the identity. -/
private theorem algebraMap_generic_apply {S : Scheme.{u}} [IsIntegral S]
    (b : S.presheaf.stalk (genericPoint S)) :
    (@algebraMap (S.presheaf.stalk (genericPoint S)) S.functionField _ _
      (stalkFunctionFieldAlgebra (X := S) (genericPoint S))) b = b := by
  change (S.presheaf.stalkSpecializes _).hom b = b
  simp

/-- For `r` in the stalk at `x`, pulling back along `f` the image of `r` in `k(X)` agrees with the
image in `k(Y)` of `f^♯` at `y` applied to the specialization of `r` to the stalk at `f y`. -/
private theorem functionFieldMap_algebraMap_stalkSpecializes' {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {x : X} {y : Y}
    (hsp : f y ⤳ x) (r : X.presheaf.stalk x) :
    functionFieldMap f (algebraMap _ X.functionField r) =
      algebraMap _ Y.functionField
        ((f.stalkMap y).hom ((X.presheaf.stalkSpecializes hsp).hom r)) := by
  rw [← functionFieldMap_algebraMap_stalk, algebraMap_stalkSpecializes]

/-- The extension of function fields `g^*` of a dominant morphism `g : T ⟶ S`, applied to the
image under `j_S` of an element `a` of the stalk of `X`, is the stalk map of `g ≫ j_S` at the
generic point of `T` applied to the specialization of `a`. -/
private theorem functionFieldMap_stalkMap_comp {X S T : Scheme.{u}} [IsIntegral S] [IsIntegral T]
    (g : T ⟶ S) [IsDominant g] (jS : S ⟶ X) (hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S))
    (a : X.presheaf.stalk (jS (genericPoint S))) :
    functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
      ((g ≫ jS).stalkMap (genericPoint T)).hom ((X.presheaf.stalkSpecializes hs).hom a) := by
  have hx : g (genericPoint T) ⤳ genericPoint S := by rw [map_genericPoint_of_isDominant g]
  have h1 := functionFieldMap_algebraMap_stalkSpecializes' g hx
    ((jS.stalkMap (genericPoint S)).hom a)
  rw [algebraMap_generic_apply, algebraMap_generic_apply] at h1
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap jS (g (genericPoint T)) (genericPoint S) hx
  rw [h1, Scheme.Hom.stalkMap_comp]
  have h3 := congrArg (fun m => m.hom a) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  change _ = (g.stalkMap (genericPoint T)).hom ((jS.stalkMap (g (genericPoint T))).hom _)
  rw [← h3]
  rfl

/-- Stalk maps at a point along equal morphisms agree on specializations. -/
private theorem stalkMap_stalkSpecializes_congr {T X : Scheme.{u}} {m m' : T ⟶ X} (hm : m = m')
    (t : T) {z : X} (h1 : m t ⤳ z) (h2 : m' t ⤳ z) (a : X.presheaf.stalk z) :
    (m.stalkMap t).hom ((X.presheaf.stalkSpecializes h1).hom a) =
      (m'.stalkMap t).hom ((X.presheaf.stalkSpecializes h2).hom a) := by
  subst hm; rfl

/-- **Residues pull back to strict transforms.** Let `f : Y ⟶ X` be a birational morphism of
normal varieties over `k`, `P` a prime divisor of `X` with strict transform `Q = f⁻¹_* P`, and
`j_S : S ⟶ X`, `j_T : T ⟶ Y` morphisms from integral schemes sending the generic points of `S`
and `T` to the generic points of `P` and `Q`, with `g : T ⟶ S` dominant and `g ≫ j_S = j_T ≫ f`. If
`ρ = Res_S σ`, then `g^* ρ = Res_T (f^* σ)`. -/
@[mmp "lem_bpr_residue_pullback"]
public theorem IsTopFormResidue.pullback_strictTransform {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S] [IsIntegral T]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f)
    {n : ℕ} {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (jS ≫ sX) n}
    (h : IsTopFormResidue sX jS σ ρ) :
    haveI : IsDominant f := hf.isDominant
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra (f ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI := isScalarTower_functionFieldMap sX f
    letI := functionFieldAlgebra (jS ≫ sX)
    letI := functionFieldAlgebra (jT ≫ f ≫ sX)
    letI := functionFieldMapAlgebra g
    haveI : IsScalarTower k S.functionField T.functionField := by
      have h := isScalarTower_functionFieldMap (jS ≫ sX) g
      rwa [← Category.assoc, hg, Category.assoc] at h
    IsTopFormResidue (f ≫ sX) jT (topFormsMap k X.functionField Y.functionField (n + 1) σ)
      (topFormsMap k S.functionField T.functionField n ρ) := by
  haveI hdom : IsDominant f := hf.isDominant
  have hgη : g (genericPoint T) = genericPoint S := map_genericPoint_of_isDominant g
  have hfy : f (jT (genericPoint T)) = jS (genericPoint S) := by
    have := congrArg (fun m => m (genericPoint T)) hg
    simpa [hgη] using this.symm
  haveI : IsNormal X := hX.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have hfP : f (jT (genericPoint T)) = P.genericPoint := hfy.trans hjS
  have hsp : f (jT (genericPoint T)) ⤳ jS (genericPoint S) := hfy ▸ specializes_rfl
  haveI : ValuationRing (X.presheaf.stalk (f (jT (genericPoint T)))) := by
    have := P.isDiscreteValuationRing_localRing
    rw [hfP]
    infer_instance
  haveI : IsIso (f.stalkMap (jT (genericPoint T))) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hf.functionFieldMap_bijective _
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  letI := functionFieldAlgebra (jS ≫ sX)
  letI := functionFieldAlgebra (jT ≫ f ≫ sX)
  letI := functionFieldMapAlgebra g
  letI := stalkAlgebra sX (jS (genericPoint S))
  letI := stalkAlgebra (f ≫ sX) (jT (genericPoint T))
  haveI : IsIso (X.presheaf.stalkSpecializes hsp) :=
    isIso_stalkSpecializes_of_eq' hfy hsp
  let φ : X.presheaf.stalk (jS (genericPoint S)) ⟶ Y.presheaf.stalk (jT (genericPoint T)) :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap (jT (genericPoint T))
  haveI : IsIso φ := inferInstance
  let eφ := (asIso φ).commRingCatIsoToRingEquiv
  have hφk : ∀ c : k, φ.hom (algebraMap k _ c) = algebraMap k _ c := by
    intro c
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sX).appTop ≫
          Y.presheaf.germ ⊤ (jT (genericPoint T)) (TopologicalSpace.Opens.mem_top _) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ (jS (genericPoint S)) (TopologicalSpace.Opens.mem_top _)) ≫ φ := by
      simp only [φ, Scheme.Hom.comp_appTop, Category.assoc,
        TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      rfl
    exact (congrArg (fun r => r.hom c) h).symm
  let e : X.presheaf.stalk (jS (genericPoint S)) ≃ₐ[k] Y.presheaf.stalk (jT (genericPoint T)) :=
    AlgEquiv.ofRingEquiv (f := eφ) hφk
  haveI : IsScalarTower k S.functionField T.functionField := by
    have h := isScalarTower_functionFieldMap (jS ≫ sX) g
    rwa [← Category.assoc, hg, Category.assoc] at h
  have he : ∀ a, e a = φ.hom a := fun a => rfl
  have hKx : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      algebraMap X.functionField Y.functionField (algebraMap _ X.functionField a) =
        algebraMap _ Y.functionField (φ.hom a) :=
    fun a => functionFieldMap_algebraMap_stalkSpecializes' f hsp a
  have hKs : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      algebraMap S.functionField T.functionField ((jS.stalkMap (genericPoint S)).hom a) =
        (jT.stalkMap (genericPoint T)).hom (φ.hom a) := by
    intro a
    have hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S) := by
      have : (g ≫ jS) (genericPoint T) = jS (genericPoint S) := by simp [hgη]
      exact this ▸ specializes_rfl
    change functionFieldMap g _ = _
    rw [functionFieldMap_stalkMap_comp g jS hs a,
      stalkMap_stalkSpecializes_congr hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  obtain ⟨t, u, xs, hmax, hu, hli, hspan, hσ, hρ⟩ := h
  have hv : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      ((Fin.cons t xs : Fin (n + 1) → X.presheaf.stalk (jS (genericPoint S))) i)) =
      (Fin.cons (KaehlerDifferential.D k _ t) fun i => KaehlerDifferential.D k _ (xs i) :
        Fin (n + 1) → Ω[(X.presheaf.stalk (jS (genericPoint S)))⁄k]) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  have hv' : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      (e ((Fin.cons t xs : Fin (n + 1) → X.presheaf.stalk (jS (genericPoint S))) i))) =
      (Fin.cons (KaehlerDifferential.D k _ (φ.hom t))
        fun i => KaehlerDifferential.D k _ (φ.hom (xs i)) :
        Fin (n + 1) → Ω[(Y.presheaf.stalk (jT (genericPoint T)))⁄k]) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [he]
  have key := kaehlerBasis_transport e (Fin.cons t xs : Fin (n + 1) → _) (by rwa [hv])
    (by rwa [hv])
  rw [hv'] at key
  unfold IsTopFormResidue
  refine ⟨φ.hom t, φ.hom u, fun i => φ.hom (xs i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg (Ideal.map eφ) hmax
    rw [Ideal.map_span, Set.image_singleton, IsLocalRing.map_ringEquiv_maximalIdeal] at h1
    exact h1
  · exact hu.map eφ
  · exact key.1
  · exact key.2
  · rw [hσ, map_smul, topFormsMap_ιMulti, ← algebraMap_smul Y.functionField]
    congr 1
    · rw [map_mul, map_inv₀, hKx, hKx]
    · congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, KaehlerDifferential.map_D, hKx]
      · simp only [Fin.cons_succ, KaehlerDifferential.map_D, hKx]
  · rw [hρ, map_smul, topFormsMap_ιMulti, ← algebraMap_smul T.functionField]
    congr 1
    · exact hKs u
    · congr 1
      funext i
      simp only [KaehlerDifferential.map_D, hKs]

end MMP.Mori

end
