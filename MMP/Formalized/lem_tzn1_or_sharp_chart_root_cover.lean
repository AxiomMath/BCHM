module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Etale.AddMonoidAlgebra

/-!
# Extracting roots of units

Let `S₀` be a scheme on which every positive integer is invertible, `H` a free abelian group of
finite rank `e`, `κ : ℤ^{r'} → H` an injective homomorphism and `ω_1, …, ω_{r'} ∈ 𝒪(S₀)ˣ`.
The closed subscheme `S` of `S₀ × Spec ℤ[H]` cut out by the equations `χ^{κ(e_i)} = ω_i`
admits an étale morphism over `S₀` to the affine space `𝔸^{e - r'}_{S₀}`.

By the elementary divisor theorem, after changing bases the equations read `s_k ^ {d_k} = ω'_k`
for units `ω'_k`, so `S` is the product of a finite étale cover of `S₀` (extraction of roots of
units) with the torus `𝔾_m^{e - r'}`, which is open in `𝔸^{e - r'}`.

## Main results

* `exists_etale_over_affineSpace_of_monomial_eq_unit`: the étale morphism `S → 𝔸^{e-r'}_{S₀}` over
  `S₀`.

## Implementation notes

* The closed subscheme `S` is the base change along `S₀ → Spec Γ(S₀, 𝒪)` of
  `Spec (Γ(S₀, 𝒪)[H] / (χ^{κ(e_i)} - ω_i)_i)`; since
  `S₀ ×_{Spec Γ(S₀, 𝒪)} Spec Γ(S₀, 𝒪)[H] = S₀ × Spec ℤ[H]`, this is the closed subscheme of
  `S₀ × Spec ℤ[H]` defined by the equations. The monomial `χ^h` is `AddMonoidAlgebra.of'`, the
  basis vector `e_i` of `ℤ^{r'} = Fin r' → ℤ` is `Pi.single i 1`, and the rank `e` is
  `Module.finrank ℤ H`.
* Abramovich and Karu state the result for a scheme over `ℂ`. The proof only uses that the
  elementary divisors of `κ` are invertible on `S₀`; the statement assumes that every positive
  integer is a unit of `Γ(S₀, 𝒪)`, i.e. that `S₀` is a scheme over `ℚ`. For a `ℂ`-scheme,
  `S₀ ×_ℂ Spec ℂ[H]` equals `S₀ × Spec ℤ[H]`, so the statement specializes to theirs.
* The affine space is `𝔸(ULift (Fin (e - r')); S₀)`, and "over `S₀`" says that composing with its
  structure morphism gives the first projection of the fibre product.
* The proof chooses, by the elementary divisor theorem, a free subgroup `F ≤ H` of rank `e - r'`
  such that `κ(ℤ^{r'}) ⊕ F` has finite index in `H` with invertible exponent. Then
  `R[ℤ^{r'} × F] → R[H]` is finite étale, and `R[H]/(χ^{κ(e_i)} - ω_i)` is its base change along
  `R[ℤ^{r'} × F] → R[F]`, `(g, x) ↦ ω^g χ^x`. Finally `R[F]` is a localization of the
  polynomial ring on `e - r'` variables.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace RootCover

open AddMonoidAlgebra TensorProduct

/-- Elementary divisors: a free subgroup `F = ℤ^K ≤ H` of rank `e - r` such that
`κ(ℤ^r) ⊕ F → H` is injective with `d`-torsion cokernel. -/
private theorem exists_decomp {H : Type u} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    {r : ℕ} (κ : (Fin r → ℤ) →+ H) (hκ : Function.Injective κ) :
    ∃ (K : Type u) (_ : Fintype K) (L : (K → ℤ) →+ H) (d : ℕ), d ≠ 0 ∧
      Fintype.card K = Module.finrank ℤ H - r ∧
      Function.Injective (κ.coprod L) ∧ ∀ h, d • h ∈ (κ.coprod L).range := by
  classical
  let b := Module.Free.chooseBasis ℤ H
  let N : Submodule ℤ H := LinearMap.range κ.toIntLinearMap
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b N
  have hnr : n = r := by
    have h1 : Module.finrank ℤ N = n := by
      rw [Module.finrank_eq_card_basis snf.bN]; simp
    have e : (Fin r → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective κ.toIntLinearMap hκ
    have h2 : Module.finrank ℤ N = r := by
      rw [← e.finrank_eq]; simp
    omega
  subst hnr
  let bM := snf.bM
  let K := {i : Module.Free.ChooseBasisIndex ℤ H // i ∉ Set.range snf.f}
  let L : (K → ℤ) →+ H := (Fintype.linearCombination ℤ (fun k : K => bM k.1)).toAddMonoidHom
  have hN : ∀ z ∈ N, z ∈ Submodule.span ℤ (bM '' Set.range snf.f) := by
    intro z hz
    have := snf.bN.sum_repr ⟨z, hz⟩
    have h2 : z = ∑ i, (snf.bN.repr ⟨z, hz⟩ i) • (snf.bN i : H) :=
      (congrArg Subtype.val this).symm.trans (by
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul])
    rw [h2]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [snf.snf i, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨snf.f i, ⟨i, rfl⟩, rfl⟩)
  have hκg : ∀ g (k : K), bM.repr (κ g) k.1 = 0 := by
    intro g k
    have := (Module.Basis.mem_span_image bM).1 (hN (κ g) ⟨g, rfl⟩)
    by_contra hne
    exact k.2 (this (by simpa using hne))
  have hL : ∀ (x : K → ℤ) (k : K), bM.repr (L x) k.1 = x k := by
    intro x k
    simp only [L, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj => by
      have : (j : Module.Free.ChooseBasisIndex ℤ H) ≠ k := fun h => hj (Subtype.ext h)
      simp [this]) (by simp)]
    simp
  have hinj : Function.Injective (κ.coprod L) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, x⟩ h
    simp only [AddMonoidHom.coprod_apply] at h
    have hx : x = 0 := by
      funext k
      have := congrArg (fun z => bM.repr z k.1) h
      simp only [map_add, Finsupp.add_apply, hκg, hL, zero_add, map_zero, Finsupp.coe_zero,
        Pi.zero_apply] at this
      simpa using this
    subst hx
    simp only [map_zero, add_zero] at h
    exact Prod.ext (hκ (by simpa using h)) rfl
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h0
    have := snf.snf i
    rw [h0, zero_smul] at this
    exact snf.bN.ne_zero i (Subtype.ext this)
  let d : ℕ := ∏ i, (snf.a i).natAbs
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => Int.natAbs_ne_zero.2 (ha i))
  have hb : ∀ i, d • bM i ∈ (κ.coprod L).range := by
    intro i
    by_cases hi : i ∈ Set.range snf.f
    · obtain ⟨k, rfl⟩ := hi
      have h1 : (snf.a k).natAbs ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
      have h2 : snf.a k ∣ (d : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h1)
      obtain ⟨c, hc⟩ := h2
      obtain ⟨g, hg⟩ := (snf.bN k).2
      refine ⟨(c • g, 0), ?_⟩
      simp only [AddMonoidHom.coprod_apply, map_zero, add_zero, map_zsmul]
      have : κ g = (snf.bN k : H) := hg
      rw [this, snf.snf k, ← natCast_zsmul, hc, smul_smul, mul_comm]
    · refine (AddMonoidHom.mem_range).2 ⟨(0, d • Pi.single ⟨i, hi⟩ 1), ?_⟩
      simp only [AddMonoidHom.coprod_apply, map_zero, zero_add, map_nsmul]
      change d • (Fintype.linearCombination ℤ (fun k : K => bM k.1)).toAddMonoidHom
        (Pi.single ⟨i, hi⟩ 1) = _
      simp [Fintype.linearCombination_apply_single]
  refine ⟨K, inferInstance, L, d, hd, ?_, hinj, ?_⟩
  · have h2 : Fintype.card (Set.range snf.f) = n := by
      simpa using (Fintype.card_congr (Equiv.ofInjective snf.f snf.f.injective)).symm
    have h3 : Fintype.card K = Fintype.card (Module.Free.ChooseBasisIndex ℤ H) - n := by
      rw [Fintype.card_subtype_compl]
      have : Fintype.card {x // x ∈ Set.range snf.f} = n := h2
      rw [this]
    rw [h3, Module.finrank_eq_card_basis bM]
  · intro h
    rw [← bM.sum_repr h, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ (fun i _ => ?_)
    rw [smul_comm]
    exact AddSubgroup.zsmul_mem _ (hb i) _

section Core

variable {R : Type u} [CommRing R] {G : Type} {F H : Type u}
  [AddCommGroup G] [AddCommGroup F] [AddCommGroup H]

/-- The ring homomorphism `R[G × F] → R[F]`, `(g, x) ↦ χ g • x`. -/
private noncomputable def piHom (χ : Multiplicative G →* Rˣ) :
    AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R F :=
  AddMonoidAlgebra.lift R (AddMonoidAlgebra R F) (G × F)
    { toFun := fun p => single (Multiplicative.toAdd p).2
        ((χ (Multiplicative.ofAdd (Multiplicative.toAdd p).1) : Rˣ) : R)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [single_mul_single] }

private theorem piHom_single (χ : Multiplicative G →* Rˣ) (g : G) (x : F) (c : R) :
    piHom χ (single (g, x) c) = single x (c * (χ (Multiplicative.ofAdd g) : R)) := by
  rw [piHom, AddMonoidAlgebra.lift_single]
  simp [smul_single']

/-- The ideal of `R[H]` generated by `χ^{κ g} - χ(g)` for all `g`. -/
private noncomputable def rootIdeal (κ : G →+ H) (χ : Multiplicative G →* Rˣ) :
    Ideal (AddMonoidAlgebra R H) :=
  Ideal.span (Set.range fun g : G => single (κ g) (1 : R) -
    algebraMap R (AddMonoidAlgebra R H) (χ (Multiplicative.ofAdd g) : R))

/-- If `R[G × F] → R[H]` is étale, then `R[F] → R[H]/(χ^{κ g} - χ(g))` is étale: the quotient is
the base change of `R[G × F] → R[H]` along `R[G × F] → R[F]`. -/
private theorem core (κ : G →+ H) (L : F →+ H) (χ : Multiplicative G →* Rˣ)
    (hj : (mapDomainAlgHom R R (κ.coprod L) :
      AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R H).toRingHom.Etale) :
    ((Ideal.Quotient.mk (rootIdeal κ χ)).comp
      (mapDomainAlgHom R R L : AddMonoidAlgebra R F →ₐ[R] AddMonoidAlgebra R H).toRingHom).Etale := by
  set I := rootIdeal κ χ with hI
  have key : ∀ g : G, Ideal.Quotient.mk I (single (κ g) (1 : R)) =
      Ideal.Quotient.mk I (algebraMap R (AddMonoidAlgebra R H) (χ (Multiplicative.ofAdd g) : R)) :=
    fun g => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨g, rfl⟩)
  letI algSU : Algebra (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) :=
    (mapDomainAlgHom R R (κ.coprod L) :
      AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R H).toRingHom.toAlgebra
  letI algST : Algebra (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R F) :=
    (piHom χ : AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R F).toRingHom.toAlgebra
  have hS : Algebra.Etale (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) := hj
  let ρ : AddMonoidAlgebra R F →+* (AddMonoidAlgebra R H ⧸ I) :=
    (Ideal.Quotient.mk I).comp
      (mapDomainAlgHom R R L : AddMonoidAlgebra R F →ₐ[R] AddMonoidAlgebra R H).toRingHom
  have hρS : ∀ s : AddMonoidAlgebra R (G × F), ρ (algebraMap _ (AddMonoidAlgebra R F) s) =
      algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H ⧸ I) s := by
    intro s
    have : ρ.comp (piHom χ : AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R F).toRingHom =
        (Ideal.Quotient.mk I).comp (mapDomainAlgHom R R (κ.coprod L) :
      AddMonoidAlgebra R (G × F) →ₐ[R] AddMonoidAlgebra R H).toRingHom := by
      refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_)
      · have h0 : (single (0 : G × F) c : R[G × F]) = single ((0 : G), (0 : F)) c := rfl
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mapDomainAlgHom_apply, ρ]
        rw [h0, piHom_single, mapDomain_single, mapDomain_single]
        simp
      · obtain ⟨g, x⟩ := m
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mapDomainAlgHom_apply, ρ]
        rw [piHom_single, mapDomain_single, mapDomain_single]
        have h1 : (single (κ.coprod L (g, x)) (1 : R) : R[H]) =
            single (κ g) (1 : R) * single (L x) (1 : R) := by
          rw [single_mul_single, mul_one]; simp
        have h2 : (single (L x) (1 * (χ (Multiplicative.ofAdd g) : R)) : R[H]) =
            algebraMap R R[H] (χ (Multiplicative.ofAdd g) : R) * single (L x) (1 : R) := by
          rw [AddMonoidAlgebra.coe_algebraMap]
          simp [single_mul_single]
        rw [h1, map_mul, key g, h2, map_mul]
    exact DFunLike.congr_fun this s
  letI algTA : Algebra (AddMonoidAlgebra R F) (AddMonoidAlgebra R H ⧸ I) := ρ.toAlgebra
  let f : AddMonoidAlgebra R F →ₐ[AddMonoidAlgebra R (G × F)] (AddMonoidAlgebra R H ⧸ I) :=
    { ρ with commutes' := hρS }
  let g : AddMonoidAlgebra R H →ₐ[AddMonoidAlgebra R (G × F)] (AddMonoidAlgebra R H ⧸ I) :=
    Ideal.Quotient.mkₐ _ I
  let Φ : (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H) →ₐ[AddMonoidAlgebra R (G × F)]
      (AddMonoidAlgebra R H ⧸ I) :=
    Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hΨ : ∀ a ∈ I, (Algebra.TensorProduct.includeRight :
      AddMonoidAlgebra R H →ₐ[AddMonoidAlgebra R (G × F)]
        AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H) a = 0 := by
    have hs : ∀ g : G, ∃ s : AddMonoidAlgebra R (G × F),
        algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) s =
          single (κ g) (1 : R) -
            algebraMap R (AddMonoidAlgebra R H) (χ (Multiplicative.ofAdd g) : R) ∧
        algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R F) s = 0 := by
      intro g
      refine ⟨single (g, (0 : F)) (1 : R) -
        algebraMap R (AddMonoidAlgebra R (G × F)) (χ (Multiplicative.ofAdd g) : R), ?_, ?_⟩
      · show mapDomainAlgHom R R (κ.coprod L) _ = _
        rw [map_sub, mapDomainAlgHom_apply, mapDomain_single, AlgHom.commutes]
        simp
      · show piHom χ _ = 0
        rw [map_sub, piHom_single, AlgHom.commutes]
        simp [AddMonoidAlgebra.coe_algebraMap]
    intro a ha
    have hle : rootIdeal κ χ ≤ RingHom.ker (Algebra.TensorProduct.includeRight :
      AddMonoidAlgebra R H →ₐ[AddMonoidAlgebra R (G × F)]
        AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := hs g
      rw [SetLike.mem_coe, RingHom.mem_ker]
      beta_reduce
      rw [← hs1]
      show Algebra.TensorProduct.includeRight
        (algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) s) = 0
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, hs2, zero_tmul]
    exact hle ha
  let Ψ : (AddMonoidAlgebra R H ⧸ I) →ₐ[AddMonoidAlgebra R (G × F)]
      (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H) :=
    Ideal.Quotient.liftₐ I Algebra.TensorProduct.includeRight hΨ
  have hΨmk : ∀ u : AddMonoidAlgebra R H, Ψ (Ideal.Quotient.mk I u) = 1 ⊗ₜ u := fun u => rfl
  have hΦ1 : ∀ (t : AddMonoidAlgebra R F) (u : AddMonoidAlgebra R H),
      Φ (t ⊗ₜ u) = ρ t * Ideal.Quotient.mk I u := fun t u => by
    simp [Φ, f, g, Algebra.TensorProduct.lift_tmul]
  have hΦΨ : Φ.comp Ψ = AlgHom.id _ _ := by
    refine AlgHom.ext fun x => ?_
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [AlgHom.comp_apply, hΨmk, hΦ1, AlgHom.id_apply]
    simp
  have hgen : ∀ s : AddMonoidAlgebra R (G × F), (1 : AddMonoidAlgebra R F) ⊗ₜ[AddMonoidAlgebra R (G × F)]
      (algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) s) =
      (algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R F) s) ⊗ₜ[AddMonoidAlgebra R (G × F)] 1 := by
    intro s
    have := (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra R (G × F))
      (A := AddMonoidAlgebra R F) (B := AddMonoidAlgebra R H)).commutes s
    rw [Algebra.TensorProduct.algebraMap_apply] at this
    exact this
  have hmove : ∀ t : AddMonoidAlgebra R F, (1 : AddMonoidAlgebra R F) ⊗ₜ[AddMonoidAlgebra R (G × F)]
      (mapDomainAlgHom R R L t : AddMonoidAlgebra R H) = t ⊗ₜ[AddMonoidAlgebra R (G × F)] 1 := by
    intro t
    have h : ((Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra R (G × F))
        (A := AddMonoidAlgebra R F) (B := AddMonoidAlgebra R H)).toRingHom.comp
          (mapDomainAlgHom R R L : AddMonoidAlgebra R F →ₐ[R] AddMonoidAlgebra R H).toRingHom) =
        (Algebra.TensorProduct.includeLeftRingHom : AddMonoidAlgebra R F →+* _) := by
      refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun x => ?_)
      · have h1 := hgen (single 0 c)
        have e1 : algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H) (single 0 c) =
            single 0 c := by
          show mapDomainAlgHom R R (κ.coprod L) _ = _
          rw [mapDomainAlgHom_apply, mapDomain_single]; simp
        have e2 : algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R F) (single 0 c) =
            single 0 c := by
          show piHom χ (single (0 : G × F) c) = _
          rw [show (0 : G × F) = ((0 : G), (0 : F)) from rfl, piHom_single]; simp
        rw [e1, e2] at h1
        simpa [mapDomainAlgHom_apply, mapDomain_single] using h1
      · have h1 := hgen (single ((0 : G), x) 1)
        have e1 : algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R H)
            (single ((0 : G), x) 1) = single (L x) 1 := by
          show mapDomainAlgHom R R (κ.coprod L) _ = _
          rw [mapDomainAlgHom_apply, mapDomain_single]; simp
        have e2 : algebraMap (AddMonoidAlgebra R (G × F)) (AddMonoidAlgebra R F)
            (single ((0 : G), x) 1) = single x 1 := by
          show piHom χ _ = _
          rw [piHom_single]; simp
        rw [e1, e2] at h1
        simpa [mapDomainAlgHom_apply, mapDomain_single] using h1
    exact DFunLike.congr_fun h t
  have hΨρ : ∀ t : AddMonoidAlgebra R F, Ψ (ρ t) = t ⊗ₜ[AddMonoidAlgebra R (G × F)] 1 := by
    intro t
    exact (hΨmk _).trans (hmove t)
  have hΨΦ : Ψ.comp Φ = AlgHom.id _ _ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine AlgHom.ext fun t => ?_
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply]
      rw [hΦ1, map_one, mul_one, hΨρ]
    · refine AlgHom.ext fun u => ?_
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [hΦ1, map_one, one_mul, hΨmk]
  let e : (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H) ≃ₐ[AddMonoidAlgebra R (G × F)]
      (AddMonoidAlgebra R H ⧸ I) := AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ
  have hT : (algebraMap (AddMonoidAlgebra R F)
      (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H)).Etale :=
    RingHom.etale_algebraMap.2 inferInstance
  have h := RingHom.Etale.respectsIso.1 _ e.toRingEquiv hT
  have hρe : ρ = e.toRingEquiv.toRingHom.comp (algebraMap (AddMonoidAlgebra R F)
      (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H)) := by
    refine RingHom.ext fun t => ?_
    show ρ t = Φ (algebraMap (AddMonoidAlgebra R F)
      (AddMonoidAlgebra R F ⊗[AddMonoidAlgebra R (G × F)] AddMonoidAlgebra R H) t)
    rw [Algebra.TensorProduct.algebraMap_apply, hΦ1, map_one, mul_one]
    rfl
  have h2 : ρ.Etale := by rw [hρe]; exact h
  exact h2

end Core

section Laurent

variable (R : Type u) [CommRing R] (K : Type u) [Fintype K]

/-- The exponent map `ℕ^K → ℤ^K`. -/
private def natToInt : (K →₀ ℕ) →+ (K → ℤ) where
  toFun s := fun k => (s k : ℤ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem natToInt_injective : Function.Injective (natToInt K) := by
  intro a b h
  ext k
  have := congrFun h k
  simpa [natToInt] using this

/-- The inclusion of the polynomial ring into the Laurent polynomial ring. -/
private noncomputable def laurentHom : MvPolynomial K R →ₐ[R] AddMonoidAlgebra R (K → ℤ) :=
  mapDomainAlgHom R R (natToInt K)

private theorem laurentHom_injective : Function.Injective (laurentHom R K) :=
  AddMonoidAlgebra.mapDomain_injective (natToInt_injective K)

private theorem laurentHom_monomial (s : K →₀ ℕ) (c : R) :
    laurentHom R K (MvPolynomial.monomial s c) = single (natToInt K s) c := by
  rw [← MvPolynomial.single_eq_monomial]
  exact mapDomain_single

/-- The product of all the variables. -/
private noncomputable def laurentP : MvPolynomial K R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : K => 1) (1 : R)

private theorem laurentHom_P :
    laurentHom R K (laurentP R K) = single (fun _ : K => (1 : ℤ)) (1 : R) := by
  rw [laurentP, laurentHom_monomial]
  congr 1

private theorem laurent_isLocalization :
    letI := (laurentHom R K).toRingHom.toAlgebra
    IsLocalization.Away (laurentP R K) (AddMonoidAlgebra R (K → ℤ)) := by
  letI := (laurentHom R K).toRingHom.toAlgebra
  have hP : algebraMap (MvPolynomial K R) (AddMonoidAlgebra R (K → ℤ)) (laurentP R K) =
      single (fun _ : K => (1 : ℤ)) (1 : R) := laurentHom_P R K
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [map_pow, hP]
    refine IsUnit.pow _ ?_
    refine ⟨⟨_, single (fun _ : K => (-1 : ℤ)) (1 : R), ?_, ?_⟩, rfl⟩ <;>
      (simp [single_mul_single, AddMonoidAlgebra.one_def]; congr 1)
  · have key : ∀ z : AddMonoidAlgebra R (K → ℤ), ∃ (n : ℕ) (x : MvPolynomial K R),
        z * (single (fun _ : K => (1 : ℤ)) (1 : R)) ^ n = laurentHom R K x := by
      intro z
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨n₁, x₁, h₁⟩ := h₁
        obtain ⟨n₂, x₂, h₂⟩ := h₂
        refine ⟨n₁ + n₂, x₁ * laurentP R K ^ n₂ + x₂ * laurentP R K ^ n₁, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, laurentHom_P, ← h₁, ← h₂]
        ring
      | single a c =>
        set n : ℕ := ∑ k, (-a k).toNat with hn
        have hle : ∀ k, -a k ≤ (n : ℤ) := by
          intro k
          have h1 : (-a k).toNat ≤ n := Finset.single_le_sum (f := fun k => (-a k).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          have h2 : -a k ≤ ((-a k).toNat : ℤ) := Int.self_le_toNat _
          omega
        refine ⟨n, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun k => (a k + n).toNat) c, ?_⟩
        rw [laurentHom_monomial, single_pow, single_mul_single]
        congr 1
        · ext k
          simp only [Pi.add_apply, Pi.smul_apply, natToInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mul_one]
          rw [Int.toNat_of_nonneg (by linarith [hle k]), nsmul_eq_mul, mul_one]
        · simp
    intro z
    obtain ⟨n, x, h⟩ := key z
    refine ⟨(x, ⟨laurentP R K ^ n, n, rfl⟩), ?_⟩
    show z * (algebraMap _ _ (laurentP R K ^ n)) = _
    rw [map_pow, hP]
    exact h
  · intro x y h
    exact ⟨1, by simp [laurentHom_injective R K h]⟩

/-- The Laurent polynomial ring is étale over the polynomial ring (it is a localization). -/
private theorem laurentHom_etale :
    (laurentHom R K : MvPolynomial K R →ₐ[R] AddMonoidAlgebra R (K → ℤ)).toRingHom.Etale := by
  letI := (laurentHom R K).toRingHom.toAlgebra
  haveI := laurent_isLocalization R K
  haveI := Algebra.Etale.of_isLocalizationAway (R := MvPolynomial K R)
    (A := AddMonoidAlgebra R (K → ℤ)) (laurentP R K)
  exact RingHom.etale_algebraMap.2 inferInstance

end Laurent

section Algebra

variable {R : Type u} [CommRing R]

/-- The group homomorphism `g ↦ ∏ ω_i ^ g_i`. -/
private noncomputable def ωhom {r : ℕ} (ω : Fin r → Rˣ) : Multiplicative (Fin r → ℤ) →* Rˣ where
  toFun g := ∏ i, ω i ^ (Multiplicative.toAdd g i)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

private theorem ωhom_single {r : ℕ} (ω : Fin r → Rˣ) (i : Fin r) :
    ωhom ω (Multiplicative.ofAdd (Pi.single i 1)) = ω i := by
  simp [ωhom, Pi.single_apply, Finset.prod_eq_single i]

private theorem span_eq_rootIdeal {H : Type u} [AddCommGroup H] {r : ℕ} (κ : (Fin r → ℤ) →+ H)
    (ω : Fin r → Rˣ) :
    Ideal.span (Set.range fun i ↦ AddMonoidAlgebra.of' R H (κ (Pi.single i 1)) -
      algebraMap R (AddMonoidAlgebra R H) (ω i : R)) = rootIdeal κ (ωhom ω) := by
  set J := Ideal.span (Set.range fun i ↦ AddMonoidAlgebra.of' R H (κ (Pi.single i 1)) -
      algebraMap R (AddMonoidAlgebra R H) (ω i : R)) with hJ
  have gen : ∀ i : Fin r, Ideal.Quotient.mk J (single (κ (Pi.single i 1)) (1 : R)) =
      Ideal.Quotient.mk J (algebraMap R (AddMonoidAlgebra R H)
        (ωhom ω (Multiplicative.ofAdd (Pi.single i 1)) : R)) := by
    intro i
    rw [ωhom_single]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, by simp [AddMonoidAlgebra.of'_apply]⟩)
  let S : AddSubgroup (Fin r → ℤ) :=
    { carrier := {g | Ideal.Quotient.mk J (single (κ g) (1 : R)) =
        Ideal.Quotient.mk J (algebraMap R (AddMonoidAlgebra R H)
          (ωhom ω (Multiplicative.ofAdd g) : R))}
      zero_mem' := by
        simp [AddMonoidAlgebra.one_def]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have h1 : (single (κ (a + b)) (1 : R) : AddMonoidAlgebra R H) =
            single (κ a) (1 : R) * single (κ b) (1 : R) := by
          rw [single_mul_single, mul_one, map_add]
        rw [h1, map_mul, ha, hb, ofAdd_add, map_mul, Units.val_mul, map_mul, map_mul]
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have h1 : (single (κ (-a)) (1 : R) : AddMonoidAlgebra R H) * single (κ a) (1 : R) = 1 := by
          rw [single_mul_single, mul_one, map_neg, neg_add_cancel]
          exact AddMonoidAlgebra.one_def.symm
        have h2 : (algebraMap R (AddMonoidAlgebra R H)
              (ωhom ω (Multiplicative.ofAdd (-a)) : R)) *
            algebraMap R (AddMonoidAlgebra R H) (ωhom ω (Multiplicative.ofAdd a) : R) = 1 := by
          rw [← map_mul, ← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
            map_one, Units.val_one, map_one]
        have hu : IsUnit (Ideal.Quotient.mk J (algebraMap R (AddMonoidAlgebra R H)
            (ωhom ω (Multiplicative.ofAdd a) : R))) :=
          (Units.isUnit (ωhom ω (Multiplicative.ofAdd a))).map
            ((Ideal.Quotient.mk J).comp (algebraMap R (AddMonoidAlgebra R H)))
        refine (hu.mul_left_inj).1 ?_
        have h3 := congrArg (Ideal.Quotient.mk J) h1
        have h4 := congrArg (Ideal.Quotient.mk J) h2
        rw [map_mul, map_one] at h3 h4
        rw [ha] at h3
        rw [h3, h4] }
  have hS : ∀ g, g ∈ S := by
    intro g
    have hg : g = ∑ i, (g i) • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hg]
    exact S.sum_mem (fun i _ => S.zsmul_mem (gen i) _)
  refine le_antisymm ?_ ?_
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨Pi.single i 1, ?_⟩
    simp [ωhom_single, AddMonoidAlgebra.of'_apply]
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact Ideal.Quotient.eq.1 (hS g)

/-- The algebraic content: `R[H]/(χ^{κ e_i} - ω_i)` is étale over a polynomial ring in `e - r`
variables. -/
private theorem exists_etale_mvPolynomial (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    {H : Type u} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    {r : ℕ} (κ : (Fin r → ℤ) →+ H) (hκ : Function.Injective κ) (ω : Fin r → Rˣ) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (Module.finrank ℤ H - r))) R →ₐ[R]
      (AddMonoidAlgebra R H ⧸ Ideal.span (Set.range fun i ↦
        AddMonoidAlgebra.of' R H (κ (Pi.single i 1)) -
          algebraMap R (AddMonoidAlgebra R H) (ω i : R))), ψ.toRingHom.Etale := by
  classical
  obtain ⟨K, hK, L, d, hd, hcard, hinj, hdiv⟩ := exists_decomp κ hκ
  rw [span_eq_rootIdeal]
  have hfin : Finite (H ⧸ (κ.coprod L).range) := by
    haveI : Module.Finite ℤ (H ⧸ (κ.coprod L).range) :=
      Module.Finite.of_surjective
        (QuotientAddGroup.mk' (κ.coprod L).range).toIntLinearMap
        (QuotientAddGroup.mk'_surjective _)
    refine Module.finite_of_fg_torsion _ ?_
    intro x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hd)⟩, ?_⟩
    change (d : ℤ) • (b : H ⧸ (κ.coprod L).range) = 0
    rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hdiv b
  have hj := (AddMonoidAlgebra.finite_and_etale_mapDomain (k := R) (κ.coprod L) d
    (hR d hd) hdiv (Or.inl ⟨hinj, hfin⟩)).2
  have h1 := core κ L (ωhom ω) hj
  have h2 := laurentHom_etale R K
  have e : ULift.{u} (Fin (Module.finrank ℤ H - r)) ≃ K :=
    Fintype.equivOfCardEq (by simp [hcard])
  let ψ₀ : MvPolynomial K R →ₐ[R] (AddMonoidAlgebra R H ⧸ rootIdeal κ (ωhom ω)) :=
    (Ideal.Quotient.mkₐ R (rootIdeal κ (ωhom ω))).comp
      ((mapDomainAlgHom R R L : AddMonoidAlgebra R (K → ℤ) →ₐ[R] AddMonoidAlgebra R H).comp
        (laurentHom R K))
  refine ⟨ψ₀.comp (MvPolynomial.renameEquiv R e : _ →ₐ[R] _), ?_⟩
  have h3 : ψ₀.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition (laurentHom R K).toRingHom
      ((Ideal.Quotient.mk (rootIdeal κ (ωhom ω))).comp
        (mapDomainAlgHom R R L : AddMonoidAlgebra R (K → ℤ) →ₐ[R] AddMonoidAlgebra R H).toRingHom)
      h2 h1
  exact RingHom.Etale.respectsIso.2 _ (MvPolynomial.renameEquiv R e).toRingEquiv h3

end Algebra

/-- An étale algebra map `R[x_σ] → A` over `R = Γ(S₀, 𝒪)` gives an étale morphism from the base
change of `Spec A` to `S₀` to `𝔸^σ_{S₀}`, over `S₀`. -/
private theorem exists_etale_pullback_affineSpace {S₀ : Scheme.{u}} {A : Type u} [CommRing A]
    [Algebra Γ(S₀, ⊤) A] {σ : Type u}
    (ψ : MvPolynomial σ Γ(S₀, ⊤) →ₐ[Γ(S₀, ⊤)] A) (hψ : ψ.toRingHom.Etale) :
    ∃ φ : pullback S₀.toSpecΓ (Spec.map (CommRingCat.ofHom (algebraMap Γ(S₀, ⊤) A))) ⟶
        𝔸(σ; S₀),
      Etale φ ∧ φ ≫ (𝔸(σ; S₀) ↘ S₀) = pullback.fst _ _ := by
  set f := S₀.toSpecΓ with hf
  set q := Spec.map (CommRingCat.ofHom (algebraMap Γ(S₀, ⊤) A)) with hq
  let ψs : Spec (CommRingCat.of A) ⟶ 𝔸(σ; Spec Γ(S₀, ⊤)) :=
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (AffineSpace.SpecIso σ Γ(S₀, ⊤)).inv
  have hψs : Etale ψs := by
    have : Etale (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).2 hψ
    infer_instance
  have hover : ψs ≫ (𝔸(σ; Spec Γ(S₀, ⊤)) ↘ Spec Γ(S₀, ⊤)) = q := by
    have hC : CommRingCat.ofHom (MvPolynomial.C : _ →+* MvPolynomial σ Γ(S₀, ⊤)) ≫
        CommRingCat.ofHom ψ.toRingHom = CommRingCat.ofHom (algebraMap Γ(S₀, ⊤) A) := by
      ext x
      simp [← MvPolynomial.algebraMap_eq]
    show (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (AffineSpace.SpecIso σ Γ(S₀, ⊤)).inv) ≫ _ = _
    rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp, hC]
  have hPB := AffineSpace.isPullback_map (n := σ) f
  have w : (pullback.snd f q ≫ ψs) ≫ (𝔸(σ; Spec Γ(S₀, ⊤)) ↘ Spec Γ(S₀, ⊤)) =
      pullback.fst f q ≫ f := by
    rw [Category.assoc, hover]
    exact (pullback.condition).symm
  let φ := hPB.lift (pullback.snd f q ≫ ψs) (pullback.fst f q) w
  have hφ1 : φ ≫ AffineSpace.map σ f = pullback.snd f q ≫ ψs := hPB.lift_fst _ _ _
  have hφ2 : φ ≫ (𝔸(σ; S₀) ↘ S₀) = pullback.fst f q := hPB.lift_snd _ _ _
  refine ⟨φ, ?_, hφ2⟩
  have hsq : IsPullback φ (pullback.snd f q) (AffineSpace.map σ f) ψs := by
    refine IsPullback.of_right (h₁₂ := (𝔸(σ; S₀) ↘ S₀))
      (h₂₂ := (𝔸(σ; Spec Γ(S₀, ⊤)) ↘ Spec Γ(S₀, ⊤))) ?_ hφ1 hPB.flip
    show IsPullback (φ ≫ (𝔸(σ; S₀) ↘ S₀)) (pullback.snd f q) f
      (ψs ≫ (𝔸(σ; Spec Γ(S₀, ⊤)) ↘ Spec Γ(S₀, ⊤)))
    rw [hφ2, hover]
    exact IsPullback.of_hasPullback f q
  exact MorphismProperty.of_isPullback hsq.flip hψs

end RootCover

/-- **Extracting roots of units.** Let `S₀` be a scheme over `ℚ`, `H` a free abelian group of
finite rank `e`, `κ : ℤ^{r} → H` injective and `ω_1, …, ω_r` units on `S₀`. The closed subscheme
of `S₀ × Spec ℤ[H]` defined by `χ^{κ(e_i)} = ω_i` admits an étale morphism over `S₀` to
`𝔸^{e - r}_{S₀}`. -/
@[mmp "lem_tzn1_or_sharp_chart_root_cover"]
public theorem exists_etale_over_affineSpace_of_monomial_eq_unit {S₀ : Scheme.{u}}
    (hS₀ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Γ(S₀, ⊤)))
    {H : Type u} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    {r : ℕ} (κ : (Fin r → ℤ) →+ H) (hκ : Function.Injective κ) (ω : Fin r → Γ(S₀, ⊤)ˣ) :
    ∃ φ : pullback S₀.toSpecΓ (Spec.map (CommRingCat.ofHom (algebraMap Γ(S₀, ⊤)
        (AddMonoidAlgebra Γ(S₀, ⊤) H ⧸ Ideal.span (Set.range fun i ↦
          AddMonoidAlgebra.of' Γ(S₀, ⊤) H (κ (Pi.single i 1)) -
            algebraMap Γ(S₀, ⊤) (AddMonoidAlgebra Γ(S₀, ⊤) H) (ω i : Γ(S₀, ⊤))))))) ⟶
        𝔸(ULift.{u} (Fin (Module.finrank ℤ H - r)); S₀),
      Etale φ ∧ φ ≫ (𝔸(ULift.{u} (Fin (Module.finrank ℤ H - r)); S₀) ↘ S₀) = pullback.fst _ _ := by
  obtain ⟨ψ, hψ⟩ := RootCover.exists_etale_mvPolynomial (R := Γ(S₀, ⊤)) hS₀ κ hκ ω
  exact RootCover.exists_etale_pullback_affineSpace ψ hψ

end MMP
