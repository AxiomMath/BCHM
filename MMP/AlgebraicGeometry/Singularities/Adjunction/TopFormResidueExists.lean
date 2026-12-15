module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.RingTheory.Kaehler.PluriformProduct

/-!
# Rational top forms with a residue exist

Let `Y` be a normal variety of dimension `n + 1` over a perfect field `k`, and `j : T ⟶ Y` a closed
immersion of an integral scheme sending the generic point of `T` to the generic point `ξ` of a
prime divisor `P` of `Y`. The local ring `𝒪 = 𝒪_{Y,ξ}` is a discrete valuation ring, smooth over
`k`, so its module of Kähler differentials `Ω¹_{𝒪/k}` is free of rank `n + 1`. Lifting a
separating transcendence basis `x̄₁, …, x̄_n` of the function field `k(T)` of `T` to
`x₁, …, x_n ∈ 𝒪` and choosing a uniformizer `t` of `𝒪`, the conormal sequence of `𝒪 → k(T)` and
Nakayama's lemma show that `dt, dx₁, …, dx_n` is a basis of `Ω¹_{𝒪/k}`. Then
`σ = dt/t ∧ dx₁ ∧ ⋯ ∧ dx_n` and `ρ = dx̄₁ ∧ ⋯ ∧ dx̄_n` are nonzero, and `ρ` is a residue of `σ`
along `T` in the sense of `Mori.IsTopFormResidue`.

## Main results

* `Mori.exists_isTopFormResidue`: there are a nonzero rational `(n + 1)`-form `σ` on `Y` and a
  nonzero rational `n`-form `ρ` on `T` such that `ρ` is a residue of `σ` along `T`.

## Implementation notes

The base field `k` is an arbitrary perfect field, whereas [BCHM] works over `ℂ`. Over a perfect
field, regularity of `Y` at `ξ` gives smoothness of `Y` at `ξ`, and `k(T)` is separably generated
over `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3 (adjunction)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Algebra

open KaehlerDifferential TensorProduct

/-- If `1 ⊗ w = 0` in `L ⊗_O M` for a quotient field `L` of `O`, then `w ∈ I • M`. -/
private theorem mem_ker_smul_top_of_one_tmul_eq_zero
    {O L M : Type*} [CommRing O] [Field L] [Algebra O L] [AddCommGroup M] [Module O M]
    (hπ : Function.Surjective (algebraMap O L)) {w : M} (h : (1 : L) ⊗ₜ[O] w = 0) :
    w ∈ RingHom.ker (algebraMap O L) • (⊤ : Submodule O M) := by
  let e : (O ⧸ RingHom.ker (Algebra.ofId O L)) ≃ₐ[O] L :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId O L) hπ
  have h1 : (1 : O ⧸ RingHom.ker (Algebra.ofId O L)) ⊗ₜ[O] w = 0 := by
    apply (LinearEquiv.rTensor M e.toLinearEquiv).injective
    simpa using h
  have h2 : (TensorProduct.mk O (O ⧸ RingHom.ker (Algebra.ofId O L)) M 1) w = 0 := h1
  exact (LinearMap.ker_tensorProductMk (R := O) (I := RingHom.ker (Algebra.ofId O L))
    (Q := M)).le h2

/-- **Nakayama for the conormal sequence.** Let `O` be a local ring with `Ω_{O/k}` finite, `O → L`
a surjection onto a field with kernel `(t)`, and `x₁, …, x_n ∈ O` whose reductions have
differentials spanning `Ω_{L/k}`. Then `dt, dx₁, …, dx_n` span `Ω_{O/k}`. -/
private theorem span_D_cons_eq_top
    {k O L : Type*} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] [Field L] [Algebra k L]
    [Algebra O L] [IsScalarTower k O L] [Module.Finite O Ω[O⁄k]]
    (hπ : Function.Surjective (algebraMap O L)) {t : O}
    (hker : RingHom.ker (algebraMap O L) = Ideal.span {t}) {n : ℕ} {x : Fin n → O}
    (hx : Submodule.span L (Set.range fun i => D k L (algebraMap O L (x i))) = ⊤) :
    Submodule.span O (Set.range (Fin.cons (D k O t) fun i => D k O (x i) :
      Fin (n + 1) → Ω[O⁄k])) = ⊤ := by
  classical
  have ht0 : algebraMap O L t = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self t
  have hIle : RingHom.ker (algebraMap O L) ≤ (⊥ : Ideal O).jacobson :=
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)).trans (by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  have hexact := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k O L hπ
  have hkerf : ∀ y, KaehlerDifferential.mapBaseChange k O L y = 0 →
      y ∈ Submodule.span L {(1 : L) ⊗ₜ[O] KaehlerDifferential.D k O t} := by
    intro y hy
    obtain ⟨z, rfl⟩ := (hexact y).mp hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    rw [hker, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul]
    refine add_mem (Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [← algebraMap_smul L t, ht0, zero_smul]
    exact zero_mem _
  refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot
    (I := RingHom.ker (algebraMap O L)) Module.Finite.fg_top hIle ?_)
  intro ω _
  have hy : KaehlerDifferential.mapBaseChange k O L ((1 : L) ⊗ₜ[O] ω) ∈
      Submodule.span L (Set.range fun i => D k L (algebraMap O L (x i))) := by
    rw [hx]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hy
  choose c' hc' using fun i => hπ (c i)
  have h1 : KaehlerDifferential.mapBaseChange k O L
      ((1 : L) ⊗ₜ[O] (ω - ∑ i, c' i • D k O (x i))) = 0 := by
    rw [TensorProduct.tmul_sub, map_sub, TensorProduct.tmul_sum, map_sum, sub_eq_zero,
      ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul L (c' i), hc', map_smul,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hkerf _ h1)
  obtain ⟨b, rfl⟩ := hπ a
  have h2 : (1 : L) ⊗ₜ[O] (ω - ∑ i, c' i • D k O (x i) - b • D k O t) = 0 := by
    rw [TensorProduct.tmul_sub, ← ha, TensorProduct.tmul_smul, ← algebraMap_smul L b, sub_self]
  have h3 := mem_ker_smul_top_of_one_tmul_eq_zero hπ h2
  have hmem : (∑ i, c' i • D k O (x i) + b • D k O t) ∈ Submodule.span O
      (Set.range (Fin.cons (D k O t) fun i => D k O (x i) : Fin (n + 1) → Ω[O⁄k])) :=
    add_mem (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i.succ, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
  have : ω = (ω - ∑ i, c' i • D k O (x i) - b • D k O t) +
      (∑ i, c' i • D k O (x i) + b • D k O t) := by abel
  rw [this]
  exact Submodule.mem_sup.mpr ⟨_, hmem, _, h3, add_comm _ _⟩

/-- The exterior product of a linearly independent family of vectors in a vector space is
nonzero. -/
private theorem ιMulti_ne_zero_of_linearIndependent {L E : Type*} [Field L] [AddCommGroup E]
    [Module L E] {n : ℕ} {v : Fin n → E} (hv : LinearIndependent L v) :
    exteriorPower.ιMulti L n v ≠ 0 := by
  classical
  let W := Submodule.span L (Set.range v)
  let b : Module.Basis (Fin n) L W := Module.Basis.span hv
  have hf : ∀ i, ∃ g : Module.Dual L E, g.comp W.subtype = b.coord i := fun i =>
    LinearMap.exists_extend (b.coord i)
  choose f hf using hf
  have hfv : ∀ i j, f j (v i) = if i = j then 1 else 0 := by
    intro i j
    have hbi : (b i : E) = v i := by
      rw [Module.Basis.span_apply]
    rw [← hbi]
    change (f j).comp W.subtype (b i) = _
    rw [hf j, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  intro h0
  have := exteriorPower.pairingDual_ιMulti_ιMulti (R := L) (M := E) f v
  rw [h0, map_zero] at this
  have hdet : Matrix.det (n := Fin n) (Matrix.of fun i j => f j (v i)) = 1 := by
    rw [← Matrix.det_one (n := Fin n)]
    congr 1
    ext i j
    rw [Matrix.of_apply, hfv, Matrix.one_apply]
  rw [hdet] at this
  exact zero_ne_one this

/-- A field `K` with finite-dimensional `Ω[K⁄k]` of dimension `n` has `n` elements whose
differentials are linearly independent. -/
theorem exists_linearIndependent_D {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [FiniteDimensional K Ω[K⁄k]] (hfr : Module.finrank K Ω[K⁄k] = n) :
    ∃ y : Fin n → K, LinearIndependent K fun i => D k K (y i) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨s, hsD, hspan, hli⟩ := exists_linearIndependent K (Set.range (D k K))
  let b := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hspan, KaehlerDifferential.span_range_derivation])
  haveI : Finite s := Module.Finite.finite_basis b
  have hcard : Nat.card s = n := by rw [← Module.finrank_eq_nat_card_basis b, hfr]
  let e : Fin n ≃ s := (finCongr hcard.symm).trans (Finite.equivFin s).symm
  refine ⟨fun i => (hsD (e i).2).choose, ?_⟩
  have : (fun i => D k K (hsD (e i).2).choose) = fun i => ((e i : s) : Ω[K⁄k]) :=
    funext fun i => (hsD (e i).2).choose_spec
  rw [this]
  exact hli.comp e e.injective

/-- Lifting differentials along a surjection `R → L` with kernel `(t)` from a local ring `R` with
free differentials of rank `n + 1`: if `dy₁, …, dy_n` span `Ω_{L/k}`, then lifts `x₁, …, x_n` of
the `yᵢ` make `dt, dx₁, …, dx_n` a basis of `Ω_{R/k}`. -/
theorem exists_lift_D_cons_basis
    {k R L : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] [Field L] [Algebra k L]
    [Algebra R L] [IsScalarTower k R L] [Module.Finite R Ω[R⁄k]] [Module.Free R Ω[R⁄k]]
    (hπ : Function.Surjective (algebraMap R L)) {t : R}
    (hker : RingHom.ker (algebraMap R L) = Ideal.span {t}) {n : ℕ}
    (hrank : Module.finrank R Ω[R⁄k] = n + 1) {y : Fin n → L}
    (hy : Submodule.span L (Set.range fun i => D k L (y i)) = ⊤) :
    ∃ x : Fin n → R, (∀ i, algebraMap R L (x i) = y i) ∧
      Submodule.span R (Set.range (Fin.cons (D k R t) fun i => D k R (x i) :
        Fin (n + 1) → Ω[R⁄k])) = ⊤ ∧
      LinearIndependent R (Fin.cons (D k R t) fun i => D k R (x i) :
        Fin (n + 1) → Ω[R⁄k]) := by
  choose x hx using fun i => hπ (y i)
  have hxy : (fun i => D k L (algebraMap R L (x i))) = fun i => D k L (y i) :=
    funext fun i => congrArg _ (hx i)
  have hspan := span_D_cons_eq_top (k := k) hπ hker (x := x) (by rw [hxy]; exact hy)
  exact ⟨x, hx, hspan, linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
    (by rw [Fintype.card_fin, hrank])⟩

/-- Linear independence of differentials of `R` is preserved by localization at `R⁰`. -/
theorem linearIndependent_D_cons_of_isFractionRing
    {k R K : Type*} [Field k] [CommRing R] [Algebra k R] [Field K] [Algebra k K] [Algebra R K]
    [IsFractionRing R K] [IsScalarTower k R K] {n : ℕ} {t : R} {x : Fin n → R}
    (hli : LinearIndependent R (Fin.cons (D k R t) fun i => D k R (x i) :
      Fin (n + 1) → Ω[R⁄k])) :
    LinearIndependent K (Fin.cons (D k K (algebraMap R K t))
      fun i => D k K (algebraMap R K (x i)) : Fin (n + 1) → Ω[K⁄k]) := by
  have := LinearIndependent.of_isLocalizedModule (R := R) K (nonZeroDivisors R)
    (KaehlerDifferential.map k k R K) hli
  convert this using 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

end Algebra

variable {k : Type u} [Field k] {Y T : Scheme.{u}} [IsIntegral Y] [IsIntegral T]

/-- **Forms with a residue exist.** Let `Y` be a normal variety of dimension `n + 1` over a
perfect field `k`, and `j : T ⟶ Y` a closed immersion of an integral scheme sending the generic
point of `T` to the generic point of a prime divisor `P` of `Y`. Then there are a nonzero rational
`(n + 1)`-form `σ` on `Y` and a nonzero rational `n`-form `ρ` on `T` such that `ρ` is a residue of
`σ` along `T`. -/
@[mmp "lem_bpr_residue_exists"]
public theorem exists_isTopFormResidue [PerfectField k] [IsLocallyNoetherian Y] [IsNormal Y]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (j : T ⟶ Y) [IsClosedImmersion j]
    (P : PrimeDivisor Y) (hP : j (genericPoint T) = P.genericPoint) {n : ℕ}
    (hY : topologicalKrullDim Y = n + 1) :
    ∃ (σ : RationalTopForms sY (n + 1)) (ρ : RationalTopForms (j ≫ sY) n),
      σ ≠ 0 ∧ ρ ≠ 0 ∧ IsTopFormResidue sY j σ ρ := by
  classical
  letI := stalkAlgebra sY (j (genericPoint T))
  letI := functionFieldAlgebra sY
  letI := functionFieldAlgebra (j ≫ sY)
  letI : Algebra (Y.presheaf.stalk (j (genericPoint T))) T.functionField :=
    (j.stalkMap (genericPoint T)).hom.toAlgebra
  haveI := isScalarTower_stalk_functionField sY (j (genericPoint T))
  obtain ⟨hdvr, hfree, hfin, hsm, -, hrank⟩ :=
    MMP.Fourfold.stalk_facts_of_eq_genericPoint (sY := sY) P hP
  obtain ⟨htow, hsurj⟩ := MMP.Fourfold.stalkMap_facts_of_isClosedImmersion (sY := sY) (j := j)
  obtain ⟨ϖ, -, hϖ0, -, hker, hϖsq, -⟩ :=
    MMP.Fourfold.exists_uniformizer_of_eq_genericPoint (sY := sY) P hP
  have hdY : (Algebra.trdeg k Y.functionField).toNat = n + 1 :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sY) (by exact_mod_cast hY)
  have hdT : (Algebra.trdeg k T.functionField).toNat = n := by
    have := MMP.Fourfold.trdeg_add_one_of_eq_genericPoint (sY := sY) (j := j) P hP
    omega
  haveI := essFiniteType_functionField (sX := j ≫ sY)
  have hfr : Module.finrank T.functionField Ω[T.functionField⁄k] = n := by
    rw [finrank_kaehlerDifferential_eq_trdeg k T.functionField, hdT]
  haveI : FiniteDimensional T.functionField Ω[T.functionField⁄k] :=
    (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k T.functionField).1
  obtain ⟨y, hy⟩ := exists_linearIndependent_D (k := k) hfr
  have hyspan : Submodule.span T.functionField
      (Set.range fun i => KaehlerDifferential.D k T.functionField (y i)) = ⊤ :=
    hy.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfr])
  obtain ⟨x, hx, hspan, hli⟩ :=
    exists_lift_D_cons_basis (k := k) hsurj hker (hrank.trans hdY) hyspan
  have hmax : IsLocalRing.maximalIdeal (Y.presheaf.stalk (j (genericPoint T))) =
      Ideal.span {ϖ} :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)).symm.trans hker
  have hϖK : algebraMap (Y.presheaf.stalk (j (genericPoint T))) Y.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (by rintro rfl; exact hϖsq (Ideal.zero_mem _))
  have hliK := linearIndependent_D_cons_of_isFractionRing (K := Y.functionField) hli
  refine ⟨((algebraMap (Y.presheaf.stalk (j (genericPoint T))) Y.functionField 1 *
          (algebraMap _ Y.functionField ϖ)⁻¹) •
        exteriorPower.ιMulti Y.functionField (n + 1)
          (Fin.cons (KaehlerDifferential.D k Y.functionField (algebraMap _ _ ϖ))
            fun i => KaehlerDifferential.D k Y.functionField (algebraMap _ _ (x i))) :
        ⋀[Y.functionField]^(n + 1) Ω[Y.functionField⁄k]),
    ((j.stalkMap (genericPoint T)).hom 1 •
        exteriorPower.ιMulti T.functionField n
          (fun i => KaehlerDifferential.D k T.functionField
            ((j.stalkMap (genericPoint T)).hom (x i))) :
        ⋀[T.functionField]^n Ω[T.functionField⁄k]), ?_, ?_, ?_⟩
  · refine smul_ne_zero ?_ (ιMulti_ne_zero_of_linearIndependent hliK)
    rw [map_one, one_mul]
    exact inv_ne_zero hϖK
  · rw [map_one, one_smul]
    refine ιMulti_ne_zero_of_linearIndependent ?_
    convert hy using 2 with i
    exact congrArg _ (hx i)
  · exact ⟨ϖ, 1, x, hmax, isUnit_one, hli, hspan, rfl, rfl⟩

end MMP.Mori

end
