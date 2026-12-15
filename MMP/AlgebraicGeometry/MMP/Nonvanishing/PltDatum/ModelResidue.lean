module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.LocalRingNonContractedDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Residues along a divisor not contracted by a birational contraction

Let `ψ : X ⤏ Z` be a birational contraction and `S` a prime divisor of `X` whose push-forward
`T = ψ_* S` is a prime divisor of `Z`. Then `ψ` identifies the local rings `𝒪_{Z,T} ≅ 𝒪_{X,S}`
inside the identification `θ : k(Z) ≅ k(X)` of function fields
(`BCHM.RationalMap.IsBirationalContractionOver.exists_ringEquiv_localRing`), hence also the residue
fields `θ_T : k(T) ≅ k(S)`. The residue condition `Mori.IsTopFormResidue` only involves the local
ring at the generic point of the divisor, the function field and the residue field, so `θ` and
`θ_T` preserve residues: if `ρ = Res_S σ`, then `ρ_T = Res_T σ_Z`, where `σ_Z` and `ρ_T` are the
forms on `Z` and `T` corresponding to `σ` and `ρ`.

## Main results

* `Mori.IsTopFormResidue.transport_of_isBirationalContractionOver`: if `ρ = Res_S σ` and
  `ψ_* S = T`, then `ρ_T = Res_T σ_Z`.

## Implementation notes

The prime divisors `S` and `T` carry their reduced closed subscheme structures
`S.idealSheaf.subscheme` and `T.idealSheaf.subscheme`. The condition `ψ_* S ≠ 0` with `ψ_* S = T`
is `Mori.RationalMap.transformPrimeDivisor ψ S = some T`.

The identification of function fields is a `k`-linear ring map `θ : k(Z) → k(X)` such that
`Spec θ`, followed by the generic point of `Z`, is the restriction of `ψ` to the generic point of
`X`, and a form `σ` on `X` is regarded as the form `σ_Z` on `Z` with `θ_* σ_Z = σ`
(`Mori.topFormsMap`). The identification of residue fields is a `k`-linear ring map
`θ_T : k(T) → k(S)` compatible with `θ` on the local rings: whenever `a ∈ 𝒪_{Z,T}` and
`b ∈ 𝒪_{X,S}` have `θ(a) = b` in `k(X)`, their reductions satisfy `θ_T(ā) = b̄`. Since the
reduction `𝒪_{Z,T} → k(T)` is surjective, `θ_T` is determined by `θ`. A form `ρ` on `S` is
regarded as the form `ρ_T` on `T` with `(θ_T)_* ρ_T = ρ`.

[BCHM], §5 states `ρ_T = Res_T σ_Z` only for the forms `σ` and `ρ = Res_S σ` of a plt datum
(`BCHM.NonvanishingPltDatum`) on normal varieties over `ℂ`. The equality `ρ_T = Res_T σ_Z` holds
for any residue `ρ = Res_S σ`, over any field, with `X` integral and `Z` integral, locally
Noetherian and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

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
  · set N := Submodule.span R' (Set.range (fun i => D k R' (e (v i))))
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

/-- **Residues along a non-contracted divisor.** Let `ψ : X ⤏ Z` be a birational contraction over
`U`, with `X` integral and `Z` integral, locally Noetherian and normal over `k`, `θ : k(Z) → k(X)`
the `k`-linear identification of function fields induced by `ψ`, and `S` a prime divisor of `X`
with `ψ_* S = T` a prime divisor of `Z`. Let `θ_T : k(T) → k(S)` be the `k`-linear identification
of residue fields compatible with `θ` on the local rings `𝒪_{Z,T}` and `𝒪_{X,S}`. If
`ρ = Res_S σ`, then `ρ_T = Res_T σ_Z`, where `θ_* σ_Z = σ` and `(θ_T)_* ρ_T = ρ`. -/
@[mmp "lem_bnv_plt_model_residue"]
public theorem IsTopFormResidue.transport_of_isBirationalContractionOver {k : Type u} [Field k]
    {X Z U : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {π : X ⟶ U} {πZ : Z ⟶ U}
    {ψ : X.RationalMap Z} (hψ : BCHM.RationalMap.IsBirationalContractionOver π πZ ψ)
    (θ : Z.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) = ψ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sZ
      θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField)
    {S : PrimeDivisor X} {T : PrimeDivisor Z}
    (hST : RationalMap.transformPrimeDivisor ψ S = some T)
    (θT : T.idealSheaf.subscheme.functionField →+* S.idealSheaf.subscheme.functionField)
    (hθTk : letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
      letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
      θT.comp (algebraMap k T.idealSheaf.subscheme.functionField) =
        algebraMap k S.idealSheaf.subscheme.functionField)
    (hθT : ∀ (a : Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))
      (b : X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))),
      θ (algebraMap _ Z.functionField a) = algebraMap _ X.functionField b →
        θT ((T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom a) =
          (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom b)
    {n : ℕ} {σ : RationalTopForms sX (n + 1)}
    {ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n}
    (h : IsTopFormResidue sX S.idealSheaf.subschemeι σ ρ)
    (σZ : RationalTopForms sZ (n + 1))
    (hσZ : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sZ; letI := θ.toAlgebra
      haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
      topFormsMap k Z.functionField X.functionField (n + 1) σZ = σ)
    (ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n)
    (hρT : letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
      letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
      letI := θT.toAlgebra
      haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
          S.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hθTk.symm
      topFormsMap k T.idealSheaf.subscheme.functionField S.idealSheaf.subscheme.functionField n
        ρT = ρ) :
    IsTopFormResidue sZ T.idealSheaf.subschemeι σZ ρT := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Z.presheaf.stalk (T.idealSheaf.subschemeι
        (genericPoint T.idealSheaf.subscheme)) ≃+*
      X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)),
      ∀ a, algebraMap (X.presheaf.stalk
          (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) X.functionField (e a) =
        θ (algebraMap (Z.presheaf.stalk (T.idealSheaf.subschemeι
          (genericPoint T.idealSheaf.subscheme))) Z.functionField a) :=
    hψ.exists_ringEquiv_localRing θ hθ hST
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sZ
  letI := θ.toAlgebra
  haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
  letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
  letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
  letI := θT.toAlgebra
  haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
      S.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hθTk.symm
  letI := stalkAlgebra sX (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))
  letI := stalkAlgebra sZ (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme))
  haveI := isScalarTower_stalk_functionField sX
    (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))
  haveI := isScalarTower_stalk_functionField sZ
    (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme))
  have hθk' : θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField := hθk
  have hinjX : Function.Injective (algebraMap
      (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
      X.functionField) := IsFractionRing.injective S.localRing X.functionField
  have he' : ∀ a : Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)),
      algebraMap (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
        X.functionField (e a) = θ (algebraMap _ Z.functionField a) := he
  have hee : ∀ a : X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)),
      θ (algebraMap _ Z.functionField (e.symm a)) = algebraMap _ X.functionField a := fun a => by
    rw [← he', e.apply_symm_apply]
  have hθbij : Function.Bijective θ := by
    refine ⟨θ.injective, fun y => ?_⟩
    obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective
      (A := X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) y
    refine ⟨algebraMap _ Z.functionField (e.symm b) / algebraMap _ Z.functionField (e.symm s), ?_⟩
    rw [map_div₀, hee, hee]
  have hek : ∀ c : k, e.symm (algebraMap k
      (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) c) =
      algebraMap k (Z.presheaf.stalk
        (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme))) c := by
    intro c
    apply e.injective
    rw [e.apply_symm_apply]
    apply hinjX
    rw [he', ← IsScalarTower.algebraMap_apply k
      (Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))
      Z.functionField,
      ← IsScalarTower.algebraMap_apply k
      (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
      X.functionField]
    exact (RingHom.congr_fun hθk' c).symm
  let eA := AlgEquiv.ofRingEquiv (f := e.symm) hek
  have hθTbij : Function.Bijective θT := by
    refine ⟨θT.injective, fun y => ?_⟩
    obtain ⟨b, hb⟩ := SurjectiveOnStalks.stalkMap_surjective S.idealSheaf.subschemeι
      (genericPoint S.idealSheaf.subscheme) y
    exact ⟨_, (hθT (e.symm b) b (hee b)).trans hb⟩
  obtain ⟨t, u, xs, hmax, hu, hli, hspan, hσ, hρ⟩ := h
  have hv : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      ((Fin.cons t xs : Fin (n + 1) → X.presheaf.stalk
        (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) i)) =
      (Fin.cons (KaehlerDifferential.D k _ t) fun i => KaehlerDifferential.D k _ (xs i) :
        Fin (n + 1) → Ω[(X.presheaf.stalk
          (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))⁄k]) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  have hv' : (fun i : Fin (n + 1) => KaehlerDifferential.D k _
      (eA ((Fin.cons t xs : Fin (n + 1) → X.presheaf.stalk
        (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) i))) =
      (Fin.cons (KaehlerDifferential.D k _ (e.symm t))
        fun i => KaehlerDifferential.D k _ (e.symm (xs i)) :
        Fin (n + 1) → Ω[(Z.presheaf.stalk
          (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))⁄k]) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp [eA]
  have hbasis := kaehlerBasis_transport eA
    (Fin.cons t xs : Fin (n + 1) → X.presheaf.stalk
        (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
    (by rwa [hv]) (by rwa [hv])
  rw [hv'] at hbasis
  unfold IsTopFormResidue
  refine ⟨e.symm t, e.symm u, fun i => e.symm (xs i), ?_, hu.map e.symm, hbasis.1, hbasis.2,
    ?_, ?_⟩
  · have h1 := congrArg (Ideal.map (e.symm : _ ≃+* _)) hmax
    rwa [Ideal.map_span, Set.image_singleton, IsLocalRing.map_ringEquiv_maximalIdeal] at h1
  · refine MMP.Mori.topFormsMap_injective_of_bijective
      (k := k) (K := Z.functionField) (L := X.functionField) hθbij (n + 1) ?_
    rw [hσZ, hσ, map_smul, topFormsMap_ιMulti, ← algebraMap_smul X.functionField
      (algebraMap (Z.presheaf.stalk (T.idealSheaf.subschemeι
          (genericPoint T.idealSheaf.subscheme))) Z.functionField (e.symm u) *
        (algebraMap (Z.presheaf.stalk (T.idealSheaf.subschemeι
          (genericPoint T.idealSheaf.subscheme))) Z.functionField (e.symm t))⁻¹)]
    congr 1
    · change _ = θ _
      rw [map_mul, map_inv₀, hee, hee]
    · congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, KaehlerDifferential.map_D]
        exact congrArg _ (hee t).symm
      · simp only [Fin.cons_succ, KaehlerDifferential.map_D]
        exact congrArg _ (hee (xs j)).symm
  · refine MMP.Mori.topFormsMap_injective_of_bijective
      (k := k) (K := T.idealSheaf.subscheme.functionField)
      (L := S.idealSheaf.subscheme.functionField) hθTbij n ?_
    rw [hρT, hρ, map_smul, topFormsMap_ιMulti,
      ← algebraMap_smul S.idealSheaf.subscheme.functionField
        ((T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom (e.symm u))]
    congr 1
    · exact (hθT (e.symm u) u (hee u)).symm
    · congr 1
      funext i
      simp only [KaehlerDifferential.map_D]
      exact congrArg _ (hθT (e.symm (xs i)) (xs i) (hee _)).symm

end MMP.Mori

end
