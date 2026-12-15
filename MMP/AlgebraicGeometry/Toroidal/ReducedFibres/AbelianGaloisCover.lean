module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.InField
public import MMP.AlgebraicGeometry.Toroidal.Vertical
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Divisor.CoveringTrick.Kawamata
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.GivenKummerCover
public import MMP.AlgebraicGeometry.Normalization.BaseChangeComponentsProjective
public import MMP.AlgebraicGeometry.Divisor.CoveringTrick.KawamataAbelianGalois
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback
public import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Reduced fibres after an abelian Galois cover of the base

Let `X` be a normal projective variety, `(B, D_B)` a smooth projective variety with a reduced snc
divisor, and `f : X → B` a projective surjective morphism which is vertical toroidal over
`(B, D_B)`. Then there is a finite abelian Galois extension `L ⊇ K(B)` such that the normalization
`p : B' → B` of `B` in `L` is a finite surjective morphism from a smooth projective variety `B'`,
`D_{B'} = p⁻¹(D_B)_red` is a reduced snc divisor, and every connected component `X'_c` of the
normalization of `X ×_B B'` is a normal projective variety such that `X'_c → B'` is weakly
semistable over `(B', D_{B'})`.

## Main results

* `IsVerticalToroidal.exists_isAbelianGalois_isWeaklySemistable_normalizationScheme`: after the
  normalization of the base in a finite abelian Galois extension of `K(B)`, every connected
  component of the normalized base change is weakly semistable (Abramovich–Karu, Proposition 5.1,
  with Kawamata's covering).

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero in place of `ℂ`.
* A vertical toroidal morphism is, in Abramovich–Karu, a dominant morphism from a normal variety;
  the normality of `X` is therefore a hypothesis. Projectivity of `X` over `k` is not assumed: it
  follows from the projectivity of `f` and of `B`, and only these are used.
* "`B'` is a smooth variety and `D_{B'}` is a reduced snc divisor" is `IsSNCPair` for `B'` with
  structure morphism `p ≫ s_B` and the divisor `Mori.preimageDivisor p D_B.supp`; "projective" is
  `IsGrothendieckProjective` of the structure morphism.
* The normalization of `X ×_B B'` is `AlgebraicGeometry.Scheme.normalizationScheme`, formed under
  the finiteness of the irreducible components of quasi-compact opens, which is asserted in the
  conclusion together with the normalization it allows to form.
* A connected component of the normalization is an open subscheme `Z` whose underlying set is
  `connectedComponent z` for some point `z`, and `X'_c → B'` is
  `Z.ι ≫ ν ≫ pr₂ : Z ⟶ X ×_B B' ⟶ B'`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Proposition 5.1
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- The pull-back of a prime divisor `P` of a smooth scheme along a morphism has a nonzero
coefficient along every prime divisor `E` lying over `P`. -/
private theorem coeff_ne_zero_of_subset_preimage {k : Type u} [Field k]
    {X B : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B] [IsNormal B]
    {sB : B ⟶ Spec (.of k)} (hsm : IsSmoothScheme sB) {f : X ⟶ B} (P : Mori.PrimeDivisor B)
    {hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B)}
    {G : Divisor X} (h : Divisor.IsPullback f (Finsupp.single P 1 : Divisor B) hD G)
    (E : Mori.PrimeDivisor X) (hE : (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B)) :
    G.coeff E ≠ 0 := by
  obtain ⟨m, hm, hmc⟩ := MMP.Threefold.Resolution.coeff_isPullback_single_eq_idealOrder P
    (MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme hsm P) h E
  rw [hmc]
  have hQa : f E.genericPoint ∈ P.support := by
    apply hE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hle : IdealSheafData.stalk (P.idealSheaf.comap f) E.genericPoint ≤
      IsLocalRing.maximalIdeal _ := by
    rw [IdealSheafData.stalk_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : x ∈ IsLocalRing.maximalIdeal _ :=
      (Stacks.Divisors.stalk_le_maximalIdeal_iff_mem_support P.idealSheaf _).mpr hQa hx
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (IsLocalRing.mem_maximalIdeal _).1 hx' (isUnit_of_map_unit _ _ hu)
  have h1 : (1 : ℕ∞) ≤ MMP.Resolution.idealOrder
      (IdealSheafData.stalk (P.idealSheaf.comap f) E.genericPoint) :=
    le_iSup₂_of_le 1 (by rw [pow_one]; exact hle) le_rfl
  rw [hm] at h1
  have : 1 ≤ m := by exact_mod_cast h1
  omega

/-- There are positive integers `m_P` divisible by every coefficient of the pull-back of the prime
divisor `P` along a prime divisor lying over `P` (for instance the product of these
coefficients). -/
private theorem exists_common_multiple {k : Type u} [Field k]
    {X B : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B] [IsNormal B]
    [IrreducibleSpace X] [CompactSpace X]
    {sB : B ⟶ Spec (.of k)} (hsm : IsSmoothScheme sB)
    (hcart : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B))
    {f : X ⟶ B} [IsDominant f] :
    ∃ m : Mori.PrimeDivisor B → ℕ, (∀ P, 0 < m P) ∧
      ∀ P : Mori.PrimeDivisor B, ∀ E : Mori.PrimeDivisor X,
      (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B) →
      ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B))
        (G : Divisor X),
        Divisor.IsPullback f (Finsupp.single P 1 : Divisor B) hD G → G.coeff E ∣ (m P : ℤ) := by
  classical
  have hD0 : ∀ P : Mori.PrimeDivisor B, ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B) :=
    fun P Z => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' f _ Z
  let G : Mori.PrimeDivisor B → Divisor X := fun P =>
    Divisor.pullback (f := f) (Finsupp.single P 1 : Divisor B) (hcart P) (hD0 P)
  refine ⟨fun P => ∏ E ∈ (G P).support, ((G P).coeff E).natAbs, fun P => ?_, ?_⟩
  · refine Finset.prod_pos fun E hE => Int.natAbs_pos.2 ?_
    exact Finsupp.mem_support_iff.mp hE
  · intro P E hE hD G' hG'
    have hGeq : G P = G' := Divisor.IsPullback.pullback_eq (hcart P) hG'
    have hne := coeff_ne_zero_of_subset_preimage hsm P hG' E hE
    rw [← hGeq] at hne ⊢
    have hmem : E ∈ (G P).support := Finsupp.mem_support_iff.mpr hne
    have := Finset.dvd_prod_of_mem (fun E => (((G P).coeff E).natAbs)) hmem
    have h2 : (((G P).coeff E).natAbs : ℤ) ∣
        ((∏ E ∈ (G P).support, ((G P).coeff E).natAbs : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 this
    exact (Int.dvd_natAbs.2 dvd_rfl).trans h2

/-- A generating set of a finite field extension contains a finite generating subset. -/
private theorem exists_finset_subset_adjoin_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (S : Set L) (h : IntermediateField.adjoin K S = ⊤) :
    ∃ T : Finset L, (T : Set L) ⊆ S ∧ IntermediateField.adjoin K (T : Set L) = ⊤ := by
  classical
  let b := Module.finBasis K L
  have hb : ∀ i, ∃ T : Finset L, (T : Set L) ⊆ S ∧
      b i ∈ IntermediateField.adjoin K (T : Set L) := by
    intro i
    have : b i ∈ IntermediateField.adjoin K S := h ▸ IntermediateField.mem_top
    exact IntermediateField.exists_finset_of_mem_adjoin this
  choose T hTS hTb using hb
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    exact hTS i hi
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    have hsp : Submodule.span K (Set.range b) ≤
        (IntermediateField.adjoin K ((Finset.univ.biUnion T : Finset L) : Set L)
          ).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.adjoin.mono K _ _ (by
        intro y hy; exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))
        (hTb i)
    exact hsp hx

/-- A locally Noetherian scheme has finitely many irreducible components in each quasi-compact
open. -/
private theorem finite_irreducibleComponents_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

/-- **Reduced fibres after an abelian Galois cover** (Abramovich–Karu, Proposition 5.1, with
Kawamata's covering). Let `f : X ⟶ B` be a projective surjective morphism from a normal variety
to a smooth projective variety with a reduced snc divisor `D_B`, vertical toroidal over
`(B, D_B)`. Then there is a finite abelian Galois extension `L` of `K(B)` such that the
normalization `p : B' ⟶ B` of `B` in `L` is finite and surjective, `B'` is projective,
`(B', p⁻¹(D_B)_red)` is an snc pair, and every connected component `Z` of the normalization of
`X ×_B B'` is a normal projective variety with `Z ⟶ B'` weakly semistable over
`(B', p⁻¹(D_B)_red)`. -/
@[mmp "prop_tsr_reduced_fibres"]
public theorem IsVerticalToroidal.exists_isAbelianGalois_isWeaklySemistable_normalizationScheme
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B : Scheme.{u}} [IsIntegral B] {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hB : IsSNCPair sB DB) (hBp : IsGrothendieckProjective sB)
    (hX : IsNormalVariety k (f ≫ sB)) (hf : IsGrothendieckProjective f) [Surjective f]
    (hvt : IsVerticalToroidal sB DB f) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra B.functionField L),
      FiniteDimensional B.functionField L ∧ IsAbelianGalois B.functionField L ∧
      IsFinite (Scheme.fromNormalizationIn B L) ∧ Surjective (Scheme.fromNormalizationIn B L) ∧
      IsGrothendieckProjective (Scheme.fromNormalizationIn B L ≫ sB) ∧
      IsSNCPair (Scheme.fromNormalizationIn B L ≫ sB)
        (preimageDivisor (Scheme.fromNormalizationIn B L) DB.supp) ∧
      ∃ hY : ∀ U : (pullback f (Scheme.fromNormalizationIn B L)).Opens,
          IsCompact (U : Set (pullback f (Scheme.fromNormalizationIn B L) : Scheme.{u})) →
          (irreducibleComponents U).Finite,
        ∀ Z : ((pullback f (Scheme.fromNormalizationIn B L)).normalizationScheme hY).Opens,
          (∃ z : (pullback f (Scheme.fromNormalizationIn B L)).normalizationScheme hY,
            (Z : Set ((pullback f (Scheme.fromNormalizationIn B L)).normalizationScheme hY)) =
            connectedComponent z) →
          IsNormalVariety k (Z.ι ≫ (pullback f (Scheme.fromNormalizationIn B L)).normalization hY ≫
            pullback.snd f (Scheme.fromNormalizationIn B L) ≫ Scheme.fromNormalizationIn B L ≫ sB) ∧
          IsGrothendieckProjective (Z.ι ≫
            (pullback f (Scheme.fromNormalizationIn B L)).normalization hY ≫
            pullback.snd f (Scheme.fromNormalizationIn B L) ≫ Scheme.fromNormalizationIn B L ≫ sB) ∧
          IsWeaklySemistable (Scheme.fromNormalizationIn B L ≫ sB)
            (preimageDivisor (Scheme.fromNormalizationIn B L) DB.supp)
            (Z.ι ≫ (pullback f (Scheme.fromNormalizationIn B L)).normalization hY ≫
              pullback.snd f (Scheme.fromNormalizationIn B L)) := by
  classical
  haveI hvarB : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : LocallyOfFiniteType sB := hvarB.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hB.isSmoothScheme
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hvarB, hsmB⟩
  haveI hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sB) := hXv.toLocallyOfFiniteType
  haveI hfl : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : IsNormal X := hX.2
  haveI : QuasiCompact (f ≫ sB) := hXv.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : IsDominant f := inferInstance
  have hcart : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B) :=
    fun P => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB).1 _
  obtain ⟨m, hmpos, hdvd⟩ := exists_common_multiple (f := f) hB.isSmoothScheme hcart
  obtain ⟨L, hL, hA, hfd, ⟨S, hS, hSpow⟩, hrest⟩ :=
    IsSNCPair.exists_kawamataCover hB hBp m (fun E _ => hmpos E)
  obtain ⟨hfin, hsurj, hproj, hsnc, hloc⟩ := hrest
  obtain ⟨T, hTS, hT⟩ := exists_finset_subset_adjoin_eq_top (K := B.functionField) S hS
  have hpow : ∀ t : T, ∃ d : ℕ, 0 < d ∧ ∃ c : B.functionField, c ≠ 0 ∧
      t.1 ^ d = algebraMap B.functionField L c := fun t => hSpow t.1 (hTS t.2)
  choose d hd c hc0 hcpow using hpow
  obtain ⟨-, hab⟩ := Scheme.finiteDimensional_and_isAbelianGalois_of_adjoin_pow_eq_functionField
    sB L d hd (fun t : T => t.1) (fun t => ⟨c t, hcpow t⟩) (by
      rw [← hT]; congr 1; ext x; simp)
  set p := Scheme.fromNormalizationIn B L with hp
  haveI : IsFinite p := hfin
  haveI : Surjective p := hsurj
  haveI hB'v : AlgebraicGeometry.IsVariety k (p ≫ sB) := hsnc.isVariety
  haveI : LocallyOfFiniteType (p ≫ sB) := hB'v.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (pullback f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f p ≫ p ≫ sB)
  have hY : ∀ U : (pullback f p).Opens, IsCompact (U : Set (pullback f p : Scheme.{u})) →
      (irreducibleComponents U).Finite := fun U hU =>
    finite_irreducibleComponents_of_isLocallyNoetherian U hU
  refine ⟨L, hL, hA, hfd, hab, hfin, hsurj, hproj, hsnc, hY, fun Z hZ => ?_⟩
  obtain ⟨z0, hz0⟩ := hZ
  obtain ⟨U, hU, hUn, hUvar, hUproj⟩ :=
    connectedComponent_normalization_pullback_isNormal_isVariety_isGrothendieckProjective
      k f p (p ≫ sB) hf hB'v hproj hY z0
  have hUZ : U = Z := SetLike.coe_injective (hU.trans hz0.symm)
  subst hUZ
  refine ⟨⟨hUvar, hUn⟩, hUproj, ?_⟩
  exact IsVerticalToroidal.isWeaklySemistable_connectedComponent_normalizationScheme hB hBp hX hf
    hvt m (fun P _ => hmpos P) (fun P _ => hdvd P) p hsnc hloc hY U ⟨z0, hz0⟩

end MMP
