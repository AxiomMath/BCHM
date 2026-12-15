module
public import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType
public import MMP.AlgebraicGeometry.Singularities.LogResolution.PrincipalizationAntiAmple
public import MMP.AlgebraicGeometry.Divisor.Negativity.FibreSupport
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension

/-!
# An anti-ample exceptional divisor over a resolution

Let `S` be a normal quasi-projective complex variety and `f₀ : W₀ ⟶ S` a projective birational
morphism from a smooth variety `W₀`. Then there are a smooth quasi-projective variety `W`, a
projective birational morphism `r : W ⟶ W₀` and an effective Cartier divisor `D` on `W`, every
component of which is exceptional over `S` for `r ≫ f₀`, such that `-D` is `(r ≫ f₀)`-ample.

This is the form, over a given resolution, of the condition in §3.1 of [BCHM] that the exceptional
locus of a log resolution supports a divisor which is anti-ample over the base. The divisor `D` is
the one given by `Intersection.IsResolution.exists_isRelativelyAmpleCartier_neg`, which lies over
the complement of the biregular locus of `f₀`, a closed subset of `S` of codimension at least two
by `Mori.two_le_closedsCodimension_compl_biregularLocus`. Its components are therefore exceptional,
and it is effective by the negativity lemma
`Flips.isEffective_and_preimage_singleton_subset_supp_or_disjoint_of_isRelativelyNef_neg`.

## Main results

* `Mori.exists_isRelativelyAmpleCartier_neg_of_isExceptionalPrimeDivisor`: the model `W`, the
  morphism `r` and the divisor `D`.

## Implementation notes

Projectivity is `AlgebraicGeometry.IsProjective` (a closed immersion into the projective bundle
of a finite-type quasi-coherent module), the notion closed under composition by
`isProjective_comp`. Smoothness of a variety `X ⟶ Spec ℂ` is `Mori.IsSmoothScheme`. A component of
`D` is a prime divisor `P` with nonzero coefficient, and it is exceptional over `S` in the sense of
`Flips.IsExceptionalPrimeDivisor` for the composite `r ≫ f₀`: `dim (r ≫ f₀)(P) ≤ dim S - 2`.
Relative ampleness of the Cartier divisor `-D` is `Flips.IsRelativelyAmpleCartier`, which needs `W`
locally Noetherian, normal and quasi-compact; these follow from `W` being a smooth variety and are
recorded as existential instance witnesses. The schemes live in universe `0`, as `Spec ℂ` does.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

private theorem withBot_add_two_le_iff_aux {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n) :
    d + 2 ≤ n ↔ 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + c = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, top_add]
      rw [this] at h
      exact ENat.top_ne_natCast n (WithBot.coe_injective h)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top =>
        exfalso
        have : ((d : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_add, add_top]
        rw [this] at h
        exact ENat.top_ne_natCast n (WithBot.coe_injective h)
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        have e1 : (((d : ℕ∞) : WithBot ℕ∞) + 2 ≤ (n : WithBot ℕ∞)) ↔ d + 2 ≤ n := by
          rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = (((d + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
            show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe,
            Nat.cast_le]
        rw [e1]
        constructor
        · intro h2
          exact_mod_cast (show 2 ≤ c by omega)
        · intro h2
          have : 2 ≤ c := by exact_mod_cast h2
          omega

/-- A prime divisor `P` of `Z` whose image `h(η_P)` has coheight at least two in `Y` is
exceptional over `Y`. -/
private theorem isExceptionalPrimeDivisor_of_two_le_coheight_aux {k : Type} [Field k]
    {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY) (h : Z ⟶ Y)
    (hZ : IsNormalVariety k (h ≫ sY)) [IsProper h] (hhb : IsBirationalMorphism h)
    (P : PrimeDivisor Z) (h2 : 2 ≤ Order.coheight (h P.genericPoint)) :
    MMP.Flips.IsExceptionalPrimeDivisor sY h P := by
  have : IsIntegral Y := hY.1.toIsIntegral
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  obtain ⟨n, hYdim⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sY
  refine ⟨hZ, hhb, inferInstance, ?_⟩
  unfold MMP.Flips.ProperDivisorOver.IsExceptional
  rw [MMP.Flips.ProperDivisorOver.center_eq_toDivisorOver_center,
    DivisorOver.center_eq_closure_genericPoint, hYdim]
  have hd := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY (h P.genericPoint)
  rw [hYdim] at hd
  exact (withBot_add_two_le_iff_aux hd).mpr h2

/-- **An anti-ample exceptional divisor over a resolution.** Let `S` be a normal quasi-projective
complex variety and `f₀ : W₀ ⟶ S` a projective birational morphism from a smooth variety `W₀`.
Then there are a smooth quasi-projective variety `W`, a projective birational morphism
`r : W ⟶ W₀` and an effective Cartier divisor `D` on `W`, all of whose components are
exceptional over `S` for `r ≫ f₀`, such that `-D` is `(r ≫ f₀)`-ample. -/
@[mmp "lem_bpr_antiample_over_resolution"]
public theorem exists_isRelativelyAmpleCartier_neg_of_isExceptionalPrimeDivisor
    {S W₀ : Scheme.{0}} [IsNormal S] {sS : S ⟶ Spec (.of ℂ)}
    (hS : IsQuasiProjectiveVariety ℂ sS) {f₀ : W₀ ⟶ S} (hW₀ : IsVariety ℂ (f₀ ≫ sS))
    (hW₀s : IsSmoothScheme (f₀ ≫ sS)) (hf₀p : IsProjective f₀)
    (hf₀b : IsBirationalMorphism f₀) :
    ∃ (W : Scheme.{0}) (r : W ⟶ W₀),
      IsQuasiProjectiveVariety ℂ (r ≫ f₀ ≫ sS) ∧ IsSmoothScheme (r ≫ f₀ ≫ sS) ∧
      IsProjective r ∧ IsBirationalMorphism r ∧
      ∃ (_ : IsLocallyNoetherian W) (_ : IsNormal W) (_ : CompactSpace W) (D : Divisor W),
        0 ≤ D ∧ D.IsCartier ∧
        (∀ P : PrimeDivisor W, D.coeff P ≠ 0 → MMP.Flips.IsExceptionalPrimeDivisor sS (r ≫ f₀) P) ∧
        MMP.Flips.IsRelativelyAmpleCartier (r ≫ f₀) (-D) := by
  classical
  have hSv : AlgebraicGeometry.IsVariety ℂ sS := ((isQuasiProjectiveVariety_iff ℂ sS).1 hS).1
  have hAmple : HasAmpleInvertibleSheaf S :=
    (hasAmpleInvertibleSheaf_iff S).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sS
        ((isQuasiProjectiveVariety_iff ℂ sS).1 hS).2)
  have hf₀m : IsProjectiveMorphism f₀ :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf f₀ hAmple).1 hf₀p
  have hres : MMP.Intersection.IsResolution sS f₀ := ⟨hSv, hW₀, hW₀s, hf₀m, hf₀b⟩
  obtain ⟨W, r, hLN, hN, hC, hresW, hWqp, D, hD, hsupp⟩ :=
    MMP.Intersection.IsResolution.exists_isRelativelyAmpleCartier_neg hS hres
  obtain ⟨-, hWv, hWsm, hrP, hrB⟩ := hresW
  haveI := hLN
  haveI := hN
  haveI := hC
  haveI : IsIntegral S := hSv.toIsIntegral
  haveI : LocallyOfFiniteType sS := hSv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian sS
  haveI : IsIntegral W₀ := hW₀.toIsIntegral
  obtain ⟨hW₀N, hW₀normal⟩ :=
    MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hW₀s
  haveI := hW₀N
  haveI := hW₀normal
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsProper r := isProper_of_isProjectiveMorphism r hrP
  haveI : IsProper f₀ := hf₀p.isProper
  haveI : IsProper (r ≫ f₀) := inferInstance
  have hfb : IsBirationalMorphism (r ≫ f₀) :=
    isBirationalMorphism_comp_of_isBirational f₀ r
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf₀b)
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hrB)
  have hX : IsNormalVariety ℂ sS := ⟨hSv, inferInstance⟩
  have hY : IsNormalVariety ℂ ((r ≫ f₀) ≫ sS) := ⟨by simpa only [Category.assoc] using hWv, hN⟩
  haveI : QuasiCompact ((r ≫ f₀) ≫ sS) := hY.1.toQuasiCompact
  obtain ⟨hDneg, hamp⟩ := hD
  have hDc : D.IsCartier := by simpa using hDneg.neg
  haveI := hSv
  haveI := hW₀
  have hcodim := MMP.Mori.two_le_closedsCodimension_compl_biregularLocus sS f₀ hf₀b
  have hexc : ∀ P : PrimeDivisor W, D.coeff P ≠ 0 →
      MMP.Flips.IsExceptionalPrimeDivisor sS (r ≫ f₀) P := fun P hP => by
    refine isExceptionalPrimeDivisor_of_two_le_coheight_aux hX (r ≫ f₀) hY hfb P ?_
    have hgen : P.genericPoint ∈ (P.support : Set W) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    have hmem := hsupp P hP ⟨r P.genericPoint, ⟨P.genericPoint, hgen, rfl⟩, rfl⟩
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.1 hcodim) _ hmem
  have hCC : MMP.Flips.IsCartierCombination (Divisor.toRDivisor D) :=
    ⟨1, fun _ => 1, fun _ => D, fun _ => hDc, by
      rw [Fin.sum_univ_one, one_smul]; rfl⟩
  have hc := (MMP.Flips.relativelyAmple_basics ((r ≫ f₀) ≫ sS) sS hY hX (r ≫ f₀) rfl).2.2.1
  have hnef : MMP.Flips.IsRelativelyNef ℂ ((r ≫ f₀) ≫ sS) (r ≫ f₀) (-Divisor.toRDivisor D) := by
    refine ⟨1, fun _ => 1, fun _ => -D, fun _ => hDneg, by simp, fun C hC x hx => ?_⟩
    obtain ⟨hL', d, -, hd, rfl⟩ := hx
    exact Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one
      (by exact_mod_cast (hc (-D) ⟨hDneg, hamp⟩ (hL' j) C hC (d j) (hd j)).le)
  have hexc' : ∀ P : PrimeDivisor W, ¬ MMP.Flips.IsExceptionalPrimeDivisor sS (r ≫ f₀) P →
      (Divisor.toRDivisor D).coeff P = 0 := fun P hP => by
    by_contra h
    exact hP (hexc P fun h0 => h (by rw [Divisor.coeff_toRDivisor, h0, Int.cast_zero]))
  have heff := (MMP.Flips.isEffective_and_preimage_singleton_subset_supp_or_disjoint_of_isRelativelyNef_neg
    ℂ sS ((r ≫ f₀) ≫ sS) hX hY (r ≫ f₀) rfl hfb hCC hexc' hnef).1
  refine ⟨W, r, hWqp, hWsm, hrP.isProjective, hrB, hLN, hN, hC, D, fun P => ?_, hDc, hexc,
    ⟨hDneg, hamp⟩⟩
  have h1 := heff P
  rw [Divisor.coeff_toRDivisor] at h1
  have h2 : (0 : ℤ) ≤ D.coeff P := by exact_mod_cast h1
  simpa [DivisorWithCoeffs.coeff_apply] using h2

end MMP.Mori

end
