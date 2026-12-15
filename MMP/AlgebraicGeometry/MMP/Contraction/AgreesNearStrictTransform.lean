module
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearPushforward

/-!
# Agreement of birational contractions carries the strict transform

Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational contractions over `U` of normal varieties, and
let `χ : Z ⤏ Z'` be the birational map with `χ ∘ ψ = ψ'`. Suppose that `ψ'` agrees with `ψ`
near a divisor `D` on `X`: `χ` restricts to an isomorphism `ι : O ≅ O'` between opens `O ⊆ Z`
containing `Supp (ψ_* D)` and `O' ⊆ Z'` containing `Supp (ψ'_* D)`. Then `ι` restricts further
to an isomorphism `τ` from `Supp (ψ_* D)` onto `Supp (ψ'_* D)`, both with their reduced induced
closed subscheme structures.

Indeed, `ι_*((ψ_* D)|_O) = (ψ'_* D)|_{O'}`, so `ι` maps the closed subset `Supp (ψ_* D)` of `O`
onto the closed subset `Supp (ψ'_* D)` of `O'`, and an isomorphism of schemes carries the
reduced induced structure on a closed subset to the reduced induced structure on its image.

## Main results

* `BCHM.RationalMap.exists_iso_suppScheme_transformDivisor_of_comp_eq`: the isomorphism
  `τ : Supp (ψ_* D) ≅ Supp (ψ'_* D)` restricting `ι`.

## Implementation notes

The reduced closed subscheme on `Supp D` is `Mori.DivisorWithCoeffs.suppScheme D`, with closed
immersion `(Mori.DivisorWithCoeffs.suppIdeal D).subschemeι` into the ambient scheme. That `τ`
restricts `ι` means: the closed immersions of `Supp (ψ_* D)` into `Z` and of `Supp (ψ'_* D)` into
`Z'` factor through `O` and `O'` by morphisms `j` and `j'`, and `τ ≫ j' = j ≫ ι`. The images then
satisfy `ι(Supp (ψ_* D) ∩ O) = Supp (ψ'_* D) ∩ O'`.

The data of agreement near `D` (`BCHM.RationalMap.AgreesNear`) enter unpacked, so that the
conclusion is stated for the given `ι`. The divisor `D` has coefficients in an arbitrary additive
commutative monoid; a prime divisor `S` is the case `D = Finsupp.single S 1`. The varieties are
assumed only as follows: `X` is integral and separated, and `Z`, `Z'` are integral, separated,
locally Noetherian and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori TopologicalSpace

/-- The range of the closed immersion of the reduced closed subscheme on a closed subset `E` is
`E`. -/
private theorem range_subschemeι_vanishingIdeal {W : Scheme.{u}} (E : Closeds W) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal E).subschemeι = (E : Set W) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp

/-- If the closed immersion of the reduced closed subscheme on `E` factors through an open `V`,
then a point of `V` is in the range of the factorization exactly when it lies in `E`. -/
private theorem mem_range_iff_of_comp_ι {W : Scheme.{u}} (V : W.Opens) (E : Closeds W)
    (k : (Scheme.IdealSheafData.vanishingIdeal E).subscheme ⟶ V.toScheme)
    (e : k ≫ V.ι = (Scheme.IdealSheafData.vanishingIdeal E).subschemeι) (y : V.toScheme) :
    y ∈ Set.range k ↔ V.ι y ∈ E := by
  have hE := range_subschemeι_vanishingIdeal E
  constructor
  · rintro ⟨a, rfl⟩
    have : V.ι (k a) = (Scheme.IdealSheafData.vanishingIdeal E).subschemeι a := by
      rw [← e]; rfl
    rw [this]
    show _ ∈ (E : Set W)
    rw [← hE]
    exact ⟨a, rfl⟩
  · intro hy
    rw [← SetLike.mem_coe, ← hE] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨a, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← ha, ← e]; rfl

/-- The closed immersion of the reduced closed subscheme on `E ⊆ V` has range inside `V`. -/
private theorem range_subschemeι_vanishingIdeal_subset_range_ι {W : Scheme.{u}} (V : W.Opens)
    (E : Closeds W) (hE : (E : Set W) ⊆ V) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal E).subschemeι ⊆ Set.range V.ι := by
  rw [range_subschemeι_vanishingIdeal, Scheme.Opens.range_ι]
  exact hE

/-- An isomorphism between opens carrying a closed subset `C` of the first, contained in the
first open, onto a closed subset `C'` of the second restricts to an isomorphism of the reduced
closed subschemes on `C` and `C'`. -/
private theorem exists_iso_vanishingIdeal_subscheme {Z Z' : Scheme.{u}} (O : Z.Opens)
    (O' : Z'.Opens) (ι : O.toScheme ≅ O'.toScheme) (C : Closeds Z) (C' : Closeds Z')
    (hC : (C : Set Z) ⊆ O) (hC' : (C' : Set Z') ⊆ O')
    (h : ∀ x : O.toScheme, O.ι x ∈ C ↔ O'.ι (ι.hom x) ∈ C') :
    ∃ τ : (Scheme.IdealSheafData.vanishingIdeal C).subscheme ≅
        (Scheme.IdealSheafData.vanishingIdeal C').subscheme,
      ∃ (j : (Scheme.IdealSheafData.vanishingIdeal C).subscheme ⟶ O.toScheme)
        (j' : (Scheme.IdealSheafData.vanishingIdeal C').subscheme ⟶ O'.toScheme),
        j ≫ O.ι = (Scheme.IdealSheafData.vanishingIdeal C).subschemeι ∧
        j' ≫ O'.ι = (Scheme.IdealSheafData.vanishingIdeal C').subschemeι ∧
        τ.hom ≫ j' = j ≫ ι.hom := by
  let j := IsOpenImmersion.lift O.ι (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
    (range_subschemeι_vanishingIdeal_subset_range_ι O C hC)
  let j' := IsOpenImmersion.lift O'.ι (Scheme.IdealSheafData.vanishingIdeal C').subschemeι
    (range_subschemeι_vanishingIdeal_subset_range_ι O' C' hC')
  have hj : j ≫ O.ι = (Scheme.IdealSheafData.vanishingIdeal C).subschemeι :=
    IsOpenImmersion.lift_fac _ _ _
  have hj' : j' ≫ O'.ι = (Scheme.IdealSheafData.vanishingIdeal C').subschemeι :=
    IsOpenImmersion.lift_fac _ _ _
  have hcj : IsClosedImmersion (j ≫ O.ι) := by rw [hj]; infer_instance
  have hcj' : IsClosedImmersion (j' ≫ O'.ι) := by rw [hj']; infer_instance
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp j O.ι
  haveI : IsClosedImmersion j' := IsClosedImmersion.of_comp j' O'.ι
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal C').subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have hrange : Set.range (j ≫ ι.hom) = Set.range j' := by
    ext y
    rw [mem_range_iff_of_comp_ι O' C' j' hj' y]
    constructor
    · rintro ⟨a, rfl⟩
      exact (h (j a)).mp ((mem_range_iff_of_comp_ι O C j hj (j a)).mp ⟨a, rfl⟩)
    · intro hy
      have hx : ι.inv y ∈ Set.range j := by
        rw [mem_range_iff_of_comp_ι O C j hj]
        have hy' : ι.hom (ι.inv y) = y := by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
        rw [h, hy']
        exact hy
      obtain ⟨a, ha⟩ := hx
      refine ⟨a, ?_⟩
      rw [Scheme.Hom.comp_apply, ha, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
  have hker : Scheme.Hom.ker j' = Scheme.Hom.ker (j ≫ ι.hom) := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range j',
      Scheme.Hom.ker_eq_vanishingIdeal_closure_range (j ≫ ι.hom), hrange]
  haveI := IsClosedImmersion.isIso_lift j' (j ≫ ι.hom) hker
  refine ⟨asIso (IsClosedImmersion.lift j' (j ≫ ι.hom) hker.le), j, j', hj, hj', ?_⟩
  exact IsClosedImmersion.lift_fac _ _ _

/-- Under an isomorphism of schemes, a prime divisor goes to the prime divisor whose generic point
is the image of its generic point. -/
private theorem exists_primeDivisor_genericPoint_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (P : MMP.Mori.PrimeDivisor A) :
    ∃ Q : MMP.Mori.PrimeDivisor B, f P.genericPoint = Q.genericPoint := by
  have hco : Order.coheight (f P.genericPoint) = 1 := by
    rw [coheight_eq_of_isOpenImmersion (x := P.genericPoint) f, P.coheight_genericPoint]
  exact ⟨PrimeDivisor.ofCoheightOne _ hco, (PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm⟩

/-- The coefficient of the transform of a divisor under an isomorphism at the prime divisor
`Q` is the coefficient at the prime divisor `P` with `f η_P = η_Q`. -/
private theorem transformDivisor_toRationalMap_apply_of_eq {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (P : MMP.Mori.PrimeDivisor A) (Q : MMP.Mori.PrimeDivisor B)
    (hPQ : f P.genericPoint = Q.genericPoint) :
    Mori.RationalMap.transformDivisor f.toRationalMap T Q = T P :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f P Q).mpr hPQ)
    (fun E' hE' => by
      have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' Q).mp hE'
      exact PrimeDivisor.genericPoint_injective
        (f.isOpenEmbedding.injective (h.trans hPQ.symm))) _

/-- If the transform of `T` under an isomorphism `f` is `T'`, then `f` maps the support of `T`
onto the support of `T'`. -/
private theorem mem_supp_iff_of_transformDivisor_eq {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    {T : DivisorWithCoeffs R A} {T' : DivisorWithCoeffs R B}
    (hT : Mori.RationalMap.transformDivisor f.toRationalMap T = T') (x : A) :
    f x ∈ T'.supp ↔ x ∈ T.supp := by
  have key : ∀ (P : MMP.Mori.PrimeDivisor A) (x : A),
      x ∈ P.support ↔ f x ∈ closure {f P.genericPoint} := by
    intro P x
    rw [PrimeDivisor.support_eq_closure,
      ← Set.image_singleton (f := f) (a := P.genericPoint)]
    have := f.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image
      ({P.genericPoint} : Set A)
    rw [this]
    rfl
  have hcoeff : ∀ (P : MMP.Mori.PrimeDivisor A) (Q : MMP.Mori.PrimeDivisor B),
      f P.genericPoint = Q.genericPoint → T'.coeff Q = T.coeff P := by
    intro P Q hPQ
    rw [← hT]
    exact transformDivisor_toRationalMap_apply_of_eq f T P Q hPQ
  rw [DivisorWithCoeffs.mem_supp_iff, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq (inv f) Q
    have hPQ : f P.genericPoint = Q.genericPoint := by
      rw [← hP, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    refine ⟨P, ?_, (key P x).mpr ?_⟩
    · rwa [← hcoeff P Q hPQ]
    · rw [hPQ]
      rw [PrimeDivisor.support_eq_closure] at hx
      exact hx
  · rintro ⟨P, hP, hx⟩
    obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_eq f P
    refine ⟨Q, ?_, ?_⟩
    · rwa [hcoeff P Q hQ]
    · rw [PrimeDivisor.support_eq_closure]
      have := (key P x).mp hx
      rwa [hQ] at this

/-- A point of an open `U` lies in the support of `D|_U` exactly when its image lies in the
support of `D`. -/
private theorem mem_supp_restrictOpen_iff {R : Type*} [Zero R] {X : Scheme.{u}} (U : X.Opens)
    (D : DivisorWithCoeffs R X) (x : U.toScheme) :
    x ∈ (D.restrictOpen U).supp ↔ U.ι x ∈ D.supp := by
  rw [DivisorWithCoeffs.mem_supp_iff, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact ⟨_, hP, (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P x).mpr
      hx⟩
  · rintro ⟨E, hE, hx⟩
    obtain ⟨P, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hx
    exact ⟨P, hE, (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P x).mp
      hx⟩

/-- **Agreement carries the strict transform.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational
contractions over `U` and `χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'`, restricting to an isomorphism
`ι : O ≅ O'` of opens with `Supp (ψ_* D) ⊆ O` and `Supp (ψ'_* D) ⊆ O'`. Then `ι` restricts to
an isomorphism `τ` of reduced closed subschemes `Supp (ψ_* D) ≅ Supp (ψ'_* D)`: the closed
immersions of the supports factor through `O` and `O'` by `j`, `j'`, and `τ ≫ j' = j ≫ ι`. -/
@[mmp "lem_bnv_agree_strict_transform"]
public theorem exists_iso_suppScheme_transformDivisor_of_comp_eq
    {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {O : Z.Opens} {O' : Z'.Opens}
    (hO : ((Mori.RationalMap.transformDivisor ψ D).supp : Set Z) ⊆ O)
    (hO' : ((Mori.RationalMap.transformDivisor ψ' D).supp : Set Z') ⊆ O')
    (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι) :
    ∃ τ : DivisorWithCoeffs.suppScheme (Mori.RationalMap.transformDivisor ψ D) ≅
        DivisorWithCoeffs.suppScheme (Mori.RationalMap.transformDivisor ψ' D),
      ∃ (j : DivisorWithCoeffs.suppScheme (Mori.RationalMap.transformDivisor ψ D) ⟶ O.toScheme)
        (j' : DivisorWithCoeffs.suppScheme (Mori.RationalMap.transformDivisor ψ' D) ⟶
          O'.toScheme),
        j ≫ O.ι = (DivisorWithCoeffs.suppIdeal
          (Mori.RationalMap.transformDivisor ψ D)).subschemeι ∧
        j' ≫ O'.ι = (DivisorWithCoeffs.suppIdeal
          (Mori.RationalMap.transformDivisor ψ' D)).subschemeι ∧
        τ.hom ≫ j' = j ≫ ι.hom := by
  have h := transformDivisor_restrictOpen_transformDivisor_of_comp_eq hψ hψ' hχ ι hι D
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  refine exists_iso_vanishingIdeal_subscheme O O' ι _ _ hO hO' fun x => ?_
  rw [← mem_supp_restrictOpen_iff, ← mem_supp_restrictOpen_iff]
  exact (mem_supp_iff_of_transformDivisor_eq ι.hom h x).symm

end MMP.BCHM.RationalMap
