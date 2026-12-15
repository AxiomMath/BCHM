module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSmooth
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints
public import MMP.AlgebraicGeometry.Toroidal.ToricChartEtaleCoordinates
public import MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback
public import MMP.AlgebraicGeometry.Toric.SmoothConeOrbitVanishing
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
public import MMP.AlgebraicGeometry.Singularities.Snc.EtaleLocalCriterion
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
import all MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback

/-!
# The boundary of the base stays snc

Let `(B, D_B = ∑_{i ∈ I} D_i)` be an snc pair over an algebraically closed field `k`, and let
`A ⊆ ℕ^I` be finite and nonempty such that the linearity subdivision `Σ_A` of the orthant
`ℝ^I_{≥0}` for the characters `∑_i a_i e_i^*`, `a ∈ A`, is a smooth fan. Let `π_B : B_A → B` be
the normalized blow-up of the monomial ideal `𝓘_A = ∑_{a ∈ A} ∏_i 𝓘_{D_i}^{a_i}`. Then `B_A` is a
smooth variety and the reduced divisor `π_B⁻¹(D_B)_red` is a reduced simple normal crossing
divisor on it; that is, `(B_A, π_B⁻¹(D_B)_red)` is again an snc pair.

The ideal `𝓘_A` is non-zero, so `B_A` is a variety, and it is smooth because `Σ_A` is smooth.
The pull-backs `G_i = π_B^* D_i` are effective Cartier divisors whose sum has support
`π_B⁻¹(D_B)`. At a closed point of `π_B⁻¹(D_B)`, an étale toric chart of `B_A`, built from an snc
chart of `B` and a smooth cone of `Σ_A`, exhibits the `G_i` as monomials in part of a system of
étale coordinates, and the étale-local criterion for snc divisors applies.

## Main results

* `IsSNCPair.isSNCPair_normalizedBlowUp_preimageDivisor`: `(B_A, π_B⁻¹(D_B)_red)` is an snc
  pair.

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support`, and `𝓘_A` is
  `monomialIdealSheaf Subtype.val A` for `A : Finset (D_B.support → ℕ)`; the smoothness
  hypothesis on `Σ_A` is spelled as in `IsSNCPair.smooth_normalizedBlowUp_monomialIdealSheaf`.
* The reduced divisor `π_B⁻¹(D_B)_red` is `Mori.preimageDivisor π_B (Supp D_B)`, the sum of
  the irreducible components of `π_B⁻¹(Supp D_B)` that are prime divisors.
* "A reduced snc divisor on the smooth variety `B_A`" is `IsSNCPair` for the structure
  morphism `π_B ≫ sB`, where `sB : B ⟶ Spec k` is the structure morphism of `B`; it records that
  `B_A` is a variety, that it is smooth, and that the divisor is a reduced snc divisor.
* [AK00] works over `ℂ`; the statement is made over an algebraically closed field `k`, as
  required by the étale-local snc criterion
  `Mori.isSNCDivisor_reducedDivisor_of_etale_local_monomial`.
* The argument `hI` is the finiteness condition needed to form `normalizedBlowUp`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace BaseSNCAux

section Pullbacks

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y]

/-- The pull-back of an effective Cartier divisor is effective. -/
private theorem nonneg_of_isPullback {f : Y ⟶ X} {B : Divisor X} (hBc : B.IsCartier)
    (hB0 : 0 ≤ B) {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : Divisor Y} (h : B.IsPullback f hB B') : 0 ≤ B' := by
  intro E
  change 0 ≤ B'.coeff E
  obtain ⟨U, hyU, φ, hφ⟩ := hBc (f E.genericPoint)
  have hE : (E.support ∩ f ⁻¹ᵁ U).Nonempty := (E.genericPoint_mem_iff (f ⁻¹ᵁ U)).mp hyU
  rw [h U φ hφ E hE]
  set W := pointComponent (f (componentGenericPoint Y E.component))
  have hW : f (componentGenericPoint Y E.component) ∈ W.1 := mem_pointComponent _
  have hsp : componentGenericPoint Y E.component ⤳ E.genericPoint := E.specializes_genericPoint
  have hsp' : f (componentGenericPoint Y E.component) ⤳ f E.genericPoint :=
    f.base.hom.map_specializes hsp
  have hyW : f E.genericPoint ∈ W.1 :=
    hsp'.mem_closed (isClosed_of_mem_irreducibleComponents _ W.2) hW
  obtain ⟨r, hr⟩ := exists_stalk_eq_of_forall_zero_le_ord hyW φ fun Γ hΓ => by
    rw [← hφ Γ ⟨_, hΓ, hyU⟩]
    exact hB0 Γ
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk (E.map_componentGenericPoint_mem f hE) (hB _) hW
  rw [pullbackComponent_eq hB hφ _ hW a ha]
  have har : (a : X.presheaf.stalk _) = (X.presheaf.stalkSpecializes hsp').hom r := by
    apply stalkToRationalFunctions_injective hW
    rw [ha, ← hr]
    change _ = (X.presheaf.stalkSpecializes hsp' ≫ X.presheaf.stalkSpecializes _).hom r
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    rfl
  set s := (f.stalkMap E.genericPoint).hom r with hsdef
  have hu : ((Units.map (f.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom a :
      (Y.presheaf.stalk _)ˣ) : Y.presheaf.stalk _) = E.toComponent.hom s := by
    change (f.stalkMap (componentGenericPoint Y E.component)).hom (a : X.presheaf.stalk _) = _
    rw [har, Scheme.Hom.stalkSpecializes_stalkMap_apply]
    rfl
  have hs0 : s ≠ 0 := by
    intro h0
    have := (Units.map (f.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom
      a).ne_zero
    rw [hu, h0, map_zero] at this
    exact this rfl
  have := E.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E.localRing
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
  have hval := E.valuation_eq_exp_ordUnit
    (Units.map (f.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom a)
  rw [hu, hv, map_mul, map_pow, map_mul, map_pow, E.valuation_toComponent_of_isUnit v.isUnit,
    E.valuation_toComponent_of_irreducible hϖ, one_mul, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at hval
  rw [← hval]
  positivity

/-- The support of a sum of effective pull-backs. -/
private theorem sum_apply_ne_zero_iff {X B : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian B] [IsNormal B] (π : X ⟶ B) {ι : Type*} [Fintype ι]
    (C : ι → Mori.PrimeDivisor B) (G : ι → Divisor X)
    (hC : ∀ a, Divisor.IsCartier (Finsupp.single (C a) 1 : Divisor B))
    (hgen : ∀ a, ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single (C a) 1 : Divisor B))
    (hG : ∀ a, Divisor.IsPullback π (Finsupp.single (C a) 1 : Divisor B) (hgen a) (G a))
    (hG0 : ∀ a, 0 ≤ G a) (Q : Mori.PrimeDivisor X) :
    (∑ a, G a) Q ≠ 0 ↔ π Q.genericPoint ∈ ⋃ a, ((C a).support : Set B) := by
  classical
  have hsupp : ∀ a, ((G a).supp : Set X) = π ⁻¹' ((C a).support : Set B) := by
    intro a
    have := MMP.Flips.supp_eq_preimage_supp_of_isPullback (hC a)
      (DivisorWithCoeffs.isEffective_iff_nonneg.mpr (by
        intro E
        change 0 ≤ DivisorWithCoeffs.coeff (Finsupp.single (C a) (1:ℤ) : Divisor B) E
        rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]; split_ifs <;> simp)) (hG a)
    rw [this, DivisorWithCoeffs.coe_supp]
    simp
  have hgenQ : Q.genericPoint ∈ Q.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  rw [Finsupp.finset_sum_apply]
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := DivisorWithCoeffs.support_subset_supp (D := G a) (E := Q) ha hgenQ
    rw [hsupp a] at h1
    exact Set.mem_iUnion.mpr ⟨a, h1⟩
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    have h1 : Q.genericPoint ∈ ((G a).supp : Set X) := by rw [hsupp a]; exact ha
    obtain ⟨P, hP, hPQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp h1
    obtain rfl := MMP.Threefold.Resolution.eq_of_genericPoint_mem_support hPQ
    intro h0
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ (G b) P := fun b _ => by
      simpa using Finsupp.le_def.mp (hG0 b) P
    exact hP ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 a (Finset.mem_univ a))

end Pullbacks

section Components

open TopologicalSpace

/-- Every irreducible subset of `C` is contained in a maximal irreducible subset of `C`. -/
private theorem exists_maximal_isIrreducible_superset {X : Type*} [TopologicalSpace X]
    {C T : Set X} (hT : IsIrreducible T) (hTC : T ⊆ C) :
    ∃ Z, Maximal (fun W => IsIrreducible W ∧ W ⊆ C) Z ∧ T ⊆ Z := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty { t : Set X | IsPreirreducible t ∧ t ⊆ C }
    (fun c hc hcc _ =>
      ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ =>
          let ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
          let ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
          Or.casesOn (hcc.total hpc hqc)
            (fun hpq : p ⊆ q =>
              let ⟨x, hxp, hxuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
              ⟨x, Set.mem_sUnion_of_mem hxp hqc, hxuv⟩)
            fun hqp : q ⊆ p =>
            let ⟨x, hxp, hxuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
            ⟨x, Set.mem_sUnion_of_mem hxp hpc, hxuv⟩,
          Set.sUnion_subset fun t ht => (hc ht).2⟩,
        fun _ hxc => Set.subset_sUnion_of_mem hxc⟩)
    T ⟨hT.isPreirreducible, hTC⟩
  have hmirr : IsIrreducible m := ⟨hT.nonempty.mono hsm, hm.prop.1⟩
  refine ⟨m, ⟨⟨hmirr, hm.prop.2⟩, fun W hW hmW => ?_⟩, hsm⟩
  exact (hm.eq_of_subset ⟨hW.1.isPreirreducible, hW.2⟩ hmW).symm.subset

open Classical in
/-- The coefficient of a prime divisor in the divisorial part of `f⁻¹(Z)`. -/
private theorem coeff_preimageDivisor {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B) (E : Mori.PrimeDivisor X) :
    DivisorWithCoeffs.coeff (preimageDivisor f Z) E =
      if Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support
        then 1 else 0 := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [hfin.mem_toFinset, Set.mem_setOf_eq]
  rfl

open Classical in
/-- The divisorial part of the preimage of the boundary of an snc pair is the reduced divisor on
the support of a divisor `∑ G a` whose prime divisors are those with generic point over
`Supp D`. -/
private theorem preimageDivisor_eq_reducedDivisor {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} (hB : IsSNCPair sB D) [IsIntegral X]
    [IsLocallyNoetherian X] [NoetherianSpace X] (π : X ⟶ B) [IsDominant π] {ι : Type*}
    [Fintype ι] (G : ι → Divisor X)
    (hG : ∀ Q : Mori.PrimeDivisor X, (∑ a, G a) Q ≠ 0 ↔ π Q.genericPoint ∈ (D.supp : Set B)) :
    preimageDivisor π D.supp = MMP.Intersection.reducedDivisor (∑ a, G a) := by
  ext Q
  rw [coeff_preimageDivisor]
  have h2 : DivisorWithCoeffs.coeff (MMP.Intersection.reducedDivisor (∑ a, G a)) Q =
      if Q ∈ (∑ a, G a).support then 1 else 0 :=
    MMP.Intersection.coeff_reducedDivisorOf _ _
  rw [h2]
  have hmax : Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ π.base ⁻¹' (D.supp : Set B))
      Q.support ↔ π Q.genericPoint ∈ (D.supp : Set B) := by
    have hgenQ : Q.genericPoint ∈ Q.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    constructor
    · intro h
      exact h.1.2 hgenQ
    · intro h
      have hcl : IsClosed (π.base ⁻¹' (D.supp : Set B)) := D.supp.isClosed.preimage π.continuous
      have hirr : IsIrreducible Q.support := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isIrreducible_singleton.closure
      have hsub : Q.support ⊆ π.base ⁻¹' (D.supp : Set B) := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact closure_minimal (Set.singleton_subset_iff.2 h) hcl
      obtain ⟨C, hC, hQC⟩ := exists_maximal_isIrreducible_superset hirr hsub
      obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal π hC
      have hQE : Q.genericPoint ∈ E.support := by rw [hE]; exact hQC hgenQ
      obtain rfl := MMP.Threefold.Resolution.eq_of_genericPoint_mem_support hQE
      rw [hE]
      exact hC
  have hmem : Q ∈ (∑ a, G a).support ↔ (∑ a, G a) Q ≠ 0 := Finsupp.mem_support_iff
  by_cases h : π Q.genericPoint ∈ (D.supp : Set B)
  · rw [if_pos (hmax.2 h), if_pos (hmem.2 ((hG Q).2 h))]
  · rw [if_neg (fun h' => h (hmax.1 h')), if_neg (fun h' => h ((hG Q).1 (hmem.1 h')))]

end Components

section Main

open TopologicalSpace

/-- The support of the divisor of one prime divisor is its support. -/
private theorem coe_supp_single {B : Scheme.{u}} (P : Mori.PrimeDivisor B) :
    ((DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B) : TopologicalSpace.Closeds B) :
      Set B) =
      (P.support : Set B) := by
  rw [DivisorWithCoeffs.coe_supp]
  simp

private theorem single_nonneg {B : Scheme.{u}} (P : Mori.PrimeDivisor B) :
    (0 : Divisor B) ≤ Finsupp.single P 1 :=
  Finsupp.single_nonneg.mpr zero_le_one

/-- The support of the pull-back of a prime divisor. -/
private theorem coe_supp_pullback {X B : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian B] [IsNormal B] {π : X ⟶ B} {P : Mori.PrimeDivisor B}
    (hC : Divisor.IsCartier (Finsupp.single P 1 : Divisor B))
    {hgen : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B)} {G : Divisor X}
    (hG : Divisor.IsPullback π (Finsupp.single P 1 : Divisor B) hgen G) :
    ((DivisorWithCoeffs.supp G : TopologicalSpace.Closeds X) : Set X) =
      π ⁻¹' (P.support : Set B) := by
  rw [MMP.Flips.supp_eq_preimage_supp_of_isPullback hC
    (DivisorWithCoeffs.isEffective_iff_nonneg.mpr (single_nonneg P)) hG, coe_supp_single]

/-- Étale monomial data at a point `x` of `X` for a morphism `π : X ⟶ B` and a divisor `D`: an
étale chart `g : Y' ⟶ X` through `x` and an étale map `e : Y' ⟶ 𝔸^n_k` such that the pull-backs
of the components of `D` to `Y'` are monomials, with pairwise distinct nonzero exponent columns, in
distinct coordinates vanishing at a point over `x`. -/
private def MonomialChartAt (k : Type u) [Field k] {B X : Scheme.{u}} [IsLocallyNoetherian B]
    [IsNormal B] (D : Divisor B) (π : X ⟶ B) (x : X) : Prop :=
  ∃ (Y' : Scheme.{u}) (_ : IsLocallyNoetherian Y') (_ : IsNormal Y') (_ : CompactSpace Y')
    (g : Y' ⟶ X) (_ : Etale g) (f : Y' ⟶ B) (_ : g ≫ π = f) (y' : Y') (_ : g.base y' = x)
    (n : Type u) (_ : Finite n) (e : Y' ⟶ 𝔸(n; Spec (.of k))) (_ : Etale e) (r : ℕ)
    (ι : Fin r → n) (_ : Function.Injective ι) (w : Fin r → Γ(Y', ⊤))
    (_ : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
    (_ : ∀ l, y' ∈ Y'.zeroLocus {w l}) (c : D.support → Fin r → ℕ)
    (_ : ∀ l, (fun α => c α l) ≠ 0) (_ : Function.Injective fun l α => c α l)
    (hf : ∀ α : D.support, ∀ Z : irreducibleComponents Y', f (componentGenericPoint Y' Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single α.1 1 : Divisor B))
    (G'' : D.support → Divisor Y')
    (_ : ∀ α, Divisor.IsPullback f (Finsupp.single α.1 1 : Divisor B) (hf α) (G'' α))
    (ψ : Fin r → (RationalFunctions Y')ˣ)
    (_ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
      (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l)),
    ∀ α, Divisor.IsLocalEquation (G'' α) ⊤ (∏ l, ψ l ^ c α l)

open Classical in
/-- **The preimage of an snc boundary under a dominant morphism, from monomial charts.** Let
`π : X ⟶ B` be a dominant morphism of a smooth variety `X` to an snc pair `(B, D)`. If every
closed point of `X` has an étale chart on which the pull-backs of the components of `D` are
monomials in part of a system of étale coordinates, then `π⁻¹(D)_red` is an snc divisor. -/
private theorem isSNCDivisor_preimageDivisor_of_charts
    {k : Type u} [Field k] [IsAlgClosed k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) (π : X ⟶ B) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [NoetherianSpace X] [IsDominant π] [IsLocallyNoetherian B] [IsNormal B]
    (hsm : Smooth (π ≫ sB))
    (hcartB : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B))
    (hcartX : ∀ G : Divisor X, Divisor.IsCartier G)
    (hchart : ∀ x : X, IsClosed ({x} : Set X) → MonomialChartAt k D π x) :
    MMP.Flips.IsSNCDivisor (π ≫ sB) (preimageDivisor π D.supp) := by
  haveI := hsm
  let s := Fintype.card D.support
  let e : Fin s ≃ D.support := (Fintype.equivFin D.support).symm
  let C : Fin s → Mori.PrimeDivisor B := fun a => (e a).1
  have hgen : ∀ a, ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single (C a) 1 : Divisor B) := fun a Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant π _ Z
  have hCc : ∀ a, Divisor.IsCartier (Finsupp.single (C a) 1 : Divisor B) := fun a => hcartB _
  choose G hG using fun a => (hCc a).exists_isPullback (f := π) (hgen a)
  have hG0 : ∀ a, 0 ≤ G a := fun a => nonneg_of_isPullback (hCc a) (single_nonneg _) (hG a)
  have hGc : ∀ a, Divisor.IsCartier (G a) := fun a => hcartX _
  have hsupp : ((D.supp : TopologicalSpace.Closeds B) : Set B) = ⋃ a, ((C a).support : Set B) := by
    rw [DivisorWithCoeffs.coe_supp]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨E, hE, hx⟩
      obtain ⟨a, ha⟩ := e.surjective ⟨E, hE⟩
      exact ⟨a, by simpa [C, ha] using hx⟩
    · rintro ⟨a, hx⟩
      exact ⟨(e a).1, (e a).2, hx⟩
  rw [preimageDivisor_eq_reducedDivisor hD π G (fun Q => (sum_apply_ne_zero_iff π C G hCc hgen hG
    hG0 Q).trans (by rw [hsupp]))]
  refine MMP.Mori.isSNCDivisor_reducedDivisor_of_etale_local_monomial (π ≫ sB) G hGc hG0 ?_
  intro x hx _
  obtain ⟨Y', _, _, _, g, _, f, hgf, y', hy', n, _, ee, _, r, ι, hι, w, hwe, hw, c, hc0, hc, hf,
    G'', hG'', ψ, hψ, hloc⟩ := hchart x hx
  subst hgf
  have hG_ : ∀ a, ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉
      DivisorWithCoeffs.supp (G a) := by
    intro a Z hmem
    have h1 : g (componentGenericPoint Y' Z) ∈ ((DivisorWithCoeffs.supp (G a) :
        TopologicalSpace.Closeds X) : Set X) := hmem
    rw [coe_supp_pullback (hCc a) (hG a)] at h1
    apply hf (e a) Z
    change π (g (componentGenericPoint Y' Z)) ∈ ((DivisorWithCoeffs.supp
      (Finsupp.single (e a).1 1 : Divisor B) : TopologicalSpace.Closeds B) : Set B)
    rw [coe_supp_single]
    exact h1
  have hG' : ∀ a, ∃ G' : Divisor Y', Divisor.IsPullback g (G a) (hG_ a) G' := fun a =>
    (hGc a).exists_isPullback (hG_ a)
  choose G' hG'p using hG'
  have hG'eq : ∀ a, G' a = G'' (e a) := by
    intro a
    have h1 := Divisor.IsPullback.comp (hCc a) (hG a) (hG'p a)
      (fun Z => hf (e a) Z)
    exact Divisor.IsPullback.eq (hCc a) h1 (hG'' (e a))
  refine ⟨Y', inferInstance, inferInstance, g, inferInstance, y', hy', n, inferInstance, ee,
    inferInstance, r, ι, hι, w, hwe, hw, fun a l => c (e a) l, ?_, ?_, hG_, G', hG'p, ψ, hψ, ?_⟩
  · intro l h
    apply hc0 l
    funext α
    obtain ⟨a, rfl⟩ := e.surjective α
    exact congrFun h a
  · intro l l' h
    apply hc
    funext α
    obtain ⟨a, rfl⟩ := e.surjective α
    exact congrFun h a
  · intro a
    rw [hG'eq a]
    exact hloc (e a)

end Main

section ToricChart

open CategoryTheory.Limits

set_option maxHeartbeats 800000 in
open Classical in
/-- The pulled-back boundary on a toric chart, for any flat model `y : Y ⟶ X_{τ'}`
compatible with the coordinates. -/
private theorem exists_isPullback_single_eq_sum_principalDivisor_of_comm
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Divisor B}
    (hD : IsSNCPair sB D) {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i)
    {r : ℕ} (hr : r ≤ n) (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hu : ∀ l : Fin n, (l : ℕ) < r → ∀ j, 0 ≤ u l j)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}))
    (t : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (ht : ∀ j, t j = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp
        intro l hl
        exact_mod_cast hu l hl j⟩)
    (s : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (hs : ∀ l, s l = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩)
    {Y : Scheme.{u}} (y : Y ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) (pV : Y ⟶ V)
    [IsLocallyNoetherian B] [IsNormal B] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [Flat y] (hcomm : ∀ j : Fin n, pV.appTop (z j) = y.appTop (t j)) :
    ∃ (φ : Fin r → (RationalFunctions Y)ˣ),
      (∀ l Z, (φ l : RationalFunctions Y) Z =
        Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial
          (y.appTop (s (Fin.castLE hr l)))) ∧
      ∀ E ∈ D.support, ∃ hE : ∀ Z, (pV ≫ q) (componentGenericPoint Y Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single E 1 : Divisor B),
        Divisor.IsPullback (pV ≫ q) (Finsupp.single E 1 : Divisor B) hE
          (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = E then u (Fin.castLE hr l) j else 0) •
            principalDivisor (φ l)) := by
  obtain ⟨hBn, hBnorm, hloc⟩ := exists_inst_B hD
  haveI := hc.isAffine
  haveI hzs := hc.smooth
  haveI hsX := smooth_toric_structure (k := k) u τ' hτ'
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) := isDomain_supportedSubalgebra _ u
  have hinj : Function.Injective (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv).1
  have hs0 : ∀ l, s l ≠ 0 := by
    intro l h0
    rw [hs l] at h0
    have := hinj (h0.trans (map_zero _).symm)
    have h2 := congrArg Subtype.val this
    simp [AddMonoidAlgebra.of'_apply] at h2
  have ha : ∀ (l : Fin r) (Z : irreducibleComponents Y),
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (y.appTop (s (Fin.castLE hr l))) ≠ 0 :=
    fun l Z => germ_appTop_ne_zero y (hs0 _) Z
  choose φ hφ using fun l : Fin r =>
    exists_unit_rationalFunctions (y.appTop (s (Fin.castLE hr l))) (ha l)
  refine ⟨φ, hφ, ?_⟩
  intro E hE
  by_cases hlab : ∃ j, (i j).1 = E
  · obtain ⟨j₀, rfl⟩ := hlab
    obtain ⟨hp, ht'⟩ : ∃ hp, t j₀ = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j₀), hp⟩ :=
      ⟨_, ht j₀⟩
    choose hd hsd using fun l : Fin n => (⟨_, hs l⟩ : ∃ h, s l = (Scheme.ΓSpecIso
      (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), h⟩)
    obtain ⟨ω, hω⟩ := exists_unit_decomp hr u hu τ' hτ' j₀ hp hd
    have ht_dec := map_decomp (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom _ _ _ ω hω (t j₀) (fun l : Fin r =>
      s (Fin.castLE hr l)) ht' (fun l => hsd _)
    have hw : pV.appTop (z j₀) = (Units.map y.appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom.toMonoidHom ω) : Γ(Y, ⊤)ˣ) *
        ∏ l : Fin r, y.appTop (s (Fin.castLE hr l)) ^ (u (Fin.castLE hr l) j₀).toNat := by
      rw [hcomm j₀, ht_dec, map_mul, map_prod, mul_comm]
      simp
    obtain ⟨hE', hpb⟩ := isPullback_single_labelled hloc q pV (i j₀).1 (z j₀)
      (hc.comap_idealSheaf j₀) (fun l : Fin r => y.appTop (s (Fin.castLE hr l))) φ hφ ha
      (fun l => (u (Fin.castLE hr l) j₀).toNat) _ hw
    refine ⟨hE', ?_⟩
    have hdiv : (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = (i j₀).1 then
          u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) =
        ∑ l : Fin r, (((u (Fin.castLE hr l) j₀).toNat : ℕ) : ℤ) • principalDivisor (φ l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [Finset.sum_eq_single j₀]
      · have h0 := hu (Fin.castLE hr l) (by simpa using l.isLt) j₀
        simp [Int.toNat_of_nonneg h0]
      · intro j _ hj
        rw [if_neg]
        intro h
        exact hj (hc.injective (Subtype.ext h))
      · simp
    rw [hdiv]
    exact hpb
  · have hlab : ∀ j, (i j).1 ≠ E := fun j h => hlab ⟨j, h⟩
    obtain ⟨hE', hpb⟩ := isPullback_single_unlabelled hloc q pV E
      (hc.preimage_support_eq_empty hE hlab)
    refine ⟨hE', ?_⟩
    have hdiv : (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = E then
          u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Finset.sum_eq_zero (fun j _ => if_neg (hlab j)), zero_smul]
    rw [hdiv]
    exact hpb

/-- A sum of principal divisors with natural coefficients is the divisor of the corresponding
product. -/
private theorem isLocalEquation_sum_smul_principalDivisor {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {r : ℕ}
    (ψ : Fin r → (RationalFunctions Y)ˣ) (c : Fin r → ℕ) :
    Divisor.IsLocalEquation (∑ l, (c l : ℤ) • principalDivisor (ψ l)) ⊤ (∏ l, ψ l ^ c l) := by
  intro E _
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  have hprod : ∀ s : Finset (Fin r), E.ord (∏ l ∈ s, ψ l ^ c l) =
      ∑ l ∈ s, (c l : ℤ) * E.ord (ψ l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ord_mul, ih,
        PrimeDivisor.ord_pow, nsmul_eq_mul]
  rw [hprod]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  have := coeff_principalDivisor (ψ l) E
  rw [DivisorWithCoeffs.coeff_apply] at this
  rw [this]

/-- Vanishing of a global section at the image of a point gives vanishing of its pull-back. -/
private theorem mem_zeroLocus_appTop {Y X : Scheme.{u}} (f : Y ⟶ X) (a : Γ(X, ⊤)) (y : Y)
    (h : f.base y ∈ X.zeroLocus {a}) : y ∈ Y.zeroLocus {f.appTop a} := by
  rw [Scheme.zeroLocus_singleton] at h ⊢
  intro hy
  apply h
  have := Scheme.preimage_basicOpen f a
  have hy' : y ∈ f ⁻¹ᵁ X.basicOpen a := by rw [this]; exact hy
  exact hy'

open Classical in
/-- Every closed point of the normalized blow-up of the base carries étale monomial data. -/
private theorem monomialChartAt_normalizedBlowUp
    {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) [IsLocallyNoetherian B] [IsNormal B]
    (A : Finset (D.support → ℕ)) (hA : A.Nonempty)
    (hsmooth : ∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (D.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (D.support → ℤ))
        (_root_.PointedCone.hull ℝ
          (Set.range fun l : D.support => (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : D.support → ℤ)))
        (A.image fun a : D.support → ℕ =>
          ∑ l : D.support, (a l : ℤ) • (LinearMap.proj l : Module.Dual ℤ (D.support → ℤ)))
        (hA.image _), PointedCone.IsSmooth τ)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite)
    (x : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
    (hx : IsClosed ({x} : Set _)) :
    MonomialChartAt k D
      (normalizedBlowUp (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)
        hI) x := by
  obtain ⟨V, q, b', n, z, i, hc, r, hr, u, hu, τ', hτ', -, Y, y, pV, hY, Q', hQ'et, hQ'π, v₀,
    -, hv₀Q, hv₀van⟩ := hD.exists_etale_pullback_affineToricVariety_normalizedBlowUp A hA hsmooth
      hI x (mem_closedPoints_iff.2 hx)
  have hmemt : ∀ j : Fin n, AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ))
      (LinearMap.proj j) ∈ supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) := by
    intro j
    classical
    subst hτ'
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    intro m hm
    obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
      simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
    show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
    rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
    simp
    intro l hl
    exact_mod_cast hu l hl j
  have hmems : ∀ l : Fin n, AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ))
      (u.dualBasis l) ∈ supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) := by
    intro l
    classical
    subst hτ'
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    intro m hm
    obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
      simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
    show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
    rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
    simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
    intro j _
    split_ifs <;> simp
  obtain ⟨t, ht⟩ : ∃ t : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤), ∀ j, t j = (Scheme.ΓSpecIso (.of
      (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), hmemt j⟩ :=
    ⟨fun j => _, fun j => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤), ∀ l, s l = (Scheme.ΓSpecIso (.of
      (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), hmems l⟩ :=
    ⟨fun l => _, fun l => rfl⟩
  have hvan : ∀ l' : Fin n, (l' : ℕ) < r → y.base v₀ ∈ (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))).zeroLocus (U := ⊤) {s l'} := by
    intro l' hl'
    rw [hs l']
    subst hτ'
    exact mem_zeroLocus_of_mem_zeroLocus_orbitIdeal_hull_basis u {l | (l : ℕ) < r} (y.base v₀)
      hv₀van (i := l') hl' ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l'),
        hmems l'⟩ (by simp [Module.Basis.coe_dualBasis])
  have hY' : IsPullback y pV
      (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        fun j : ULift.{u} (Fin n) ↦ t j.down)
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down) := by
    have e : (fun j : ULift.{u} (Fin n) => t j.down) = fun j : ULift.{u} (Fin n) =>
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
        ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j.down),
          hmemt j.down⟩ := funext fun j => ht j.down
    rw [e]
    exact hY
  obtain ⟨Y', hY'aff, hv₀Y', -, hsmY', m, hrm, ee, hee, -, hcoord⟩ :=
    hc.exists_etale_affineSpace_appTop_coord_eq hr u hu τ' hτ' t ht s hs y pV hY' v₀
  haveI hyS : Smooth y := MorphismProperty.of_isPullback (P := @Smooth) hY'.flip hc.smooth
  haveI : Smooth (Y'.ι ≫ pV ≫ q ≫ sB) := hsmY'
  obtain ⟨hnoeth, hnorm⟩ : IsLocallyNoetherian Y'.toScheme ∧ IsNormal Y'.toScheme := by
    have key : ∀ f : Y'.toScheme ⟶ Spec (.of k), Smooth f →
        IsLocallyNoetherian Y'.toScheme ∧ IsNormal Y'.toScheme := fun f _ =>
      ⟨LocallyOfFiniteType.isLocallyNoetherian f, isNormal_of_smooth_over_field f⟩
    exact key (Y'.ι ≫ pV ≫ q ≫ sB) hsmY'
  haveI := hnoeth
  haveI := hnorm
  haveI : IsAffine Y'.toScheme := hY'aff
  haveI : Etale ee := hee
  haveI : Etale Q' := hQ'et
  have hcomm : ∀ j : Fin n, (Y'.ι ≫ pV).appTop (z j) = (Y'.ι ≫ y).appTop (t j) := by
    intro j
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [appTop_eq_of_isPullback hY' (ULift.up j)]
  obtain ⟨φ, hφ, hdiv⟩ := exists_isPullback_single_eq_sum_principalDivisor_of_comm hD hc hr u hu
    τ' hτ' t ht s hs (Y'.ι ≫ y) (Y'.ι ≫ pV) hcomm
  let a : D.support → Fin r → ℤ := fun α l =>
    ∑ j : Fin n, if (i j).1 = α.1 then u (Fin.castLE hr l) j else 0
  have ha_nonneg : ∀ α l, 0 ≤ a α l := by
    intro α l
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hu (Fin.castLE hr l) (by simpa using l.isLt) j
    · exact le_rfl
  have ha_i : ∀ j₀ l, a ⟨(i j₀).1, (i j₀).2.1⟩ l = u (Fin.castLE hr l) j₀ := by
    intro j₀ l
    simp only [a]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (hc.injective (Subtype.ext h))
    · simp
  let c : D.support → Fin r → ℕ := fun α l => (a α l).toNat
  have hca : ∀ α l, ((c α l : ℕ) : ℤ) = a α l := fun α l => Int.toNat_of_nonneg (ha_nonneg α l)
  choose hE hpb using fun α : D.support => hdiv α.1 α.2
  have hGeq : ∀ α : D.support, (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = α.1 then
      u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) =
      ∑ l : Fin r, (c α l : ℤ) • principalDivisor (φ l) := by
    intro α
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hca]
  obtain ⟨y'pt, hy'pt⟩ : ∃ p : Y'.toScheme, Y'.ι.base p = v₀ := ⟨⟨v₀, hv₀Y'⟩, rfl⟩
  refine ⟨Y'.toScheme, inferInstance, inferInstance, inferInstance, Y'.ι ≫ Q', inferInstance,
    (Y'.ι ≫ pV) ≫ q, ?_, y'pt, ?_, ULift.{u} (Fin m), inferInstance, ee, hee, r,
    fun l => ⟨Fin.castLE hrm l⟩, ?_,
    fun l => ee.appTop (AffineSpace.coord (Spec (.of k)) ⟨Fin.castLE hrm l⟩), fun l => rfl, ?_,
    c, ?_, ?_, hE, fun α => ∑ l : Fin r, (c α l : ℤ) • principalDivisor (φ l), ?_, φ, ?_, ?_⟩
  · rw [Category.assoc, hQ'π, Category.assoc]
  · show Q'.base (Y'.ι.base y'pt) = x
    rw [hy'pt]
    exact hv₀Q
  · intro l l' h
    have := congrArg ULift.down h
    exact Fin.castLE_injective hrm this
  · intro l
    beta_reduce
    rw [hcoord l]
    refine mem_zeroLocus_appTop (Y'.ι ≫ y) _ y'pt ?_
    show y.base (Y'.ι.base y'pt) ∈ _
    rw [hy'pt]
    exact hvan (Fin.castLE hr l) (by simpa using l.isLt)
  · intro l h
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, u (Fin.castLE hr l) j₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact u.ne_zero (Fin.castLE hr l) (funext hcon)
    have h1 : 0 < u (Fin.castLE hr l) j₀ :=
      lt_of_le_of_ne (hu (Fin.castLE hr l) (by simpa using l.isLt) j₀) (Ne.symm hj₀)
    have h2 := congrFun h ⟨(i j₀).1, (i j₀).2.1⟩
    simp only [Pi.zero_apply, c] at h2
    rw [ha_i] at h2
    omega
  · intro l l' h
    have h1 : ∀ j₀, u (Fin.castLE hr l) j₀ = u (Fin.castLE hr l') j₀ := by
      intro j₀
      have h2 := congrFun h ⟨(i j₀).1, (i j₀).2.1⟩
      simp only [c] at h2
      rw [ha_i, ha_i] at h2
      have := hu (Fin.castLE hr l) (by simpa using l.isLt) j₀
      have := hu (Fin.castLE hr l') (by simpa using l'.isLt) j₀
      omega
    have h3 : u (Fin.castLE hr l) = u (Fin.castLE hr l') := funext h1
    exact Fin.castLE_injective hr (u.injective h3)
  · intro α
    have := hpb α
    rw [hGeq α] at this
    exact this
  · intro l Z
    beta_reduce
    rw [hcoord l]
    exact hφ l Z
  · intro α
    exact isLocalEquation_sum_smul_principalDivisor φ (c α)

end ToricChart

section Misc

open TopologicalSpace

private theorem not_mem_bot_closeds {B : Scheme.{u}} {x : B} (hx : x ∈ (⊥ : Closeds B)) : False := by
  have : x ∈ ((⊥ : Closeds B) : Set B) := hx
  rw [Closeds.coe_bot] at this
  exact this

private theorem mem_support_pow {B : Scheme.{u}} (J : B.IdealSheafData) (n : ℕ) {x : B}
    (hx : x ∈ (J ^ n).support) : x ∈ J.support := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds hx).elim
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

private theorem exists_mem_support_of_mem_support_prod {B : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (J : ι → B.IdealSheafData) {x : B} (hx : x ∈ (∏ i ∈ s, J i).support) :
    ∃ i ∈ s, x ∈ (J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds hx).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- The monomial ideal of a nonempty set of exponents is nonzero on an integral scheme. -/
private theorem monomialIdealSheaf_ne_bot {B : Scheme.{u}} [IsIntegral B] {ι : Type*} [Fintype ι]
    (C : ι → Mori.PrimeDivisor B) (A : Finset (ι → ℕ)) (hA : A.Nonempty) :
    monomialIdealSheaf C A ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have hle : (∏ i, (C i).idealSheaf ^ a i) ≤ monomialIdealSheaf C A :=
    Finset.single_le_sum (f := fun a => ∏ i, (C i).idealSheaf ^ a i) (fun _ _ => bot_le) ha
  have h0 : (∏ i, (C i).idealSheaf ^ a i) = ⊥ := le_bot_iff.mp (h ▸ hle)
  have hξ : genericPoint B ∈ ((∏ i, (C i).idealSheaf ^ a i).support : Set B) := by
    rw [h0]
    simp [Scheme.IdealSheafData.support_bot]
  obtain ⟨i, -, hi⟩ := exists_mem_support_of_mem_support_prod Finset.univ
    (fun i => (C i).idealSheaf ^ a i) hξ
  have hi' := mem_support_pow _ _ hi
  have h1 : (genericPoint B) ∈ (C i).support := hi'
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  have h2 : (C i).genericPoint ⤳ genericPoint B := specializes_iff_mem_closure.2 h1
  have h3 : (C i).genericPoint = genericPoint B :=
    (Specializes.antisymm h2 (genericPoint_specializes _)).eq
  have h4 : Order.coheight (genericPoint B) = 0 :=
    Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  have h5 := (C i).coheight_genericPoint
  rw [h3, h4] at h5
  exact zero_ne_one h5

/-- If `μ` is an isomorphism over a dense open `U`, then `μ` is dominant. -/
private theorem denseRange_of_isIso_restrict {B Z : Scheme.{u}} (μ : B ⟶ Z) (U : Z.Opens)
    [IsIso (μ ∣_ U)] (hU : Dense (U : Set Z)) : DenseRange μ := by
  refine hU.mono ?_
  intro u hu
  let q : U.toScheme := ⟨u, hu⟩
  let p := inv (μ ∣_ U) q
  refine ⟨(μ ⁻¹ᵁ U).ι p, ?_⟩
  have h1 : (μ ∣_ U) p = q := by
    show (inv (μ ∣_ U) ≫ μ ∣_ U) q = q
    simp
  calc μ ((μ ⁻¹ᵁ U).ι p) = U.ι ((μ ∣_ U) p) := by
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    _ = u := by rw [h1]; rfl

end Misc

end BaseSNCAux

open Classical in
/-- **The boundary of the base stays snc.** Let `(B, D)` be an snc pair over an algebraically
closed field `k`, and `A ⊆ ℕ^{D.support}` finite and nonempty such that every cone of the
linearity subdivision `Σ_A` of the orthant `ℝ^{D.support}_{≥0}` for the characters
`∑_l a_l e_l^*`, `a ∈ A`, is smooth. Let `π_B : B_A ⟶ B` be the normalized blow-up of `B` along
the monomial ideal `𝓘_A`. Then `B_A` is a smooth variety over `k` and `π_B⁻¹(D)_red` is a reduced
snc divisor on it. -/
@[mmp "lem_tsr_ak_base_snc"]
public theorem IsSNCPair.isSNCPair_normalizedBlowUp_preimageDivisor
    {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) (A : Finset (D.support → ℕ)) (hA : A.Nonempty)
    (hsmooth : ∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (D.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (D.support → ℤ))
        (_root_.PointedCone.hull ℝ
          (Set.range fun l : D.support => (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : D.support → ℤ)))
        (A.image fun a : D.support → ℕ =>
          ∑ l : D.support, (a l : ℤ) • (LinearMap.proj l : Module.Dual ℤ (D.support → ℤ)))
        (hA.image _), PointedCone.IsSmooth τ)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite) :
    IsSNCPair
      (normalizedBlowUp (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)
        hI ≫ sB)
      (preimageDivisor
        (normalizedBlowUp (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)
          hI) D.supp) := by
  haveI : AlgebraicGeometry.IsVariety k sB := hD.isVariety
  haveI : LocallyOfFiniteType sB := hD.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsIntegral B := hD.isVariety.toIsIntegral
  have hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hD.isSmoothScheme
  haveI := hsmB
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  have hne := BaseSNCAux.monomialIdealSheaf_ne_bot
    (Subtype.val : D.support → Mori.PrimeDivisor B) A hA
  obtain ⟨hXvar, hXnormal⟩ := isVariety_normalizedBlowUp_and_isNormal sB _ hne hI
  have hsmX := hD.smooth_normalizedBlowUp_monomialIdealSheaf A hA hsmooth hI
  haveI := hXvar
  haveI := hXnormal
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    hXvar.toIsIntegral
  haveI : LocallyOfFiniteType (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) :=
    hXvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)
  haveI : QuasiCompact (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) :=
    hXvar.toQuasiCompact
  haveI : CompactSpace (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    QuasiCompact.compactSpace_of_compactSpace (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) := {}
  haveI hiso : IsIso (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ∣_
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support _ hI
  have hUne := (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top _ hne).1
  haveI : IsDominant (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI) :=
    ⟨BaseSNCAux.denseRange_of_isIso_restrict _
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A).support.compl
      (((monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A).support.isClosed.isOpen_compl).dense
        hUne)⟩
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hD.isVariety, hsmB⟩
  haveI : IsSmoothVariety k (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) :=
    (isSmoothVariety_iff k _).2 ⟨hXvar, hsmX⟩
  have hcartB : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B) :=
    fun P => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB).1 _
  have hcartX := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)).1
  refine ⟨hXvar, (isSmoothScheme_iff _).2 hsmX, ?_⟩
  exact BaseSNCAux.isSNCDivisor_preimageDivisor_of_charts hD _ hsmX hcartB hcartX
    (fun x hx => BaseSNCAux.monomialChartAt_normalizedBlowUp hD A hA hsmooth hI x hx)

end MMP
