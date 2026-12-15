module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearPushforward

/-!
# Transport of Cartier divisors along birational contractions agreeing near a divisor

Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational contractions, and let `S` be a prime divisor on `X`
with `T = ψ_* S` and `T' = ψ'_* S`. Suppose that `ψ'` agrees with `ψ` near `S`: the birational map
`χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'` restricts to an isomorphism `ι : O ≅ O'` of opens containing `T` and
`T'`. If `D` is a divisor on `X` such that `ψ_* D` is Cartier on an open neighbourhood of `T`, then
`ψ'_* D` is Cartier on an open neighbourhood of `T'`.

If `V` is an open neighbourhood of `T` on which `ψ_* D` is Cartier, then `ι(V ∩ O)` is an open
neighbourhood of `ι(T ∩ O) = T'` in `O'`, and `(ψ'_* D)|_{ι(V ∩ O)} = ι_*((ψ_* D)|_{V ∩ O})` is
the image of a Cartier divisor under an isomorphism, hence Cartier.

## Main results

* `BCHM.RationalMap.AgreesNear.exists_isCartier_restrictOpen_transformDivisor`: if `ψ'` agrees
  with `ψ` near `E` and `ψ_* D` is Cartier on an open neighbourhood of `Supp (ψ_* E)`, then
  `ψ'_* D` is Cartier on an open neighbourhood of `Supp (ψ'_* E)`.

## Implementation notes

In [BCHM] agreement is near the prime divisor `S`. `BCHM.RationalMap.AgreesNear` expresses
agreement near any divisor `E` on `X` with coefficients in an additive commutative monoid, with
neighbourhoods of `Supp (ψ_* E)` and `Supp (ψ'_* E)` in place of neighbourhoods of `T` and `T'`;
for `E = Finsupp.single S 1` the supports `Supp (ψ_* E)` and `Supp (ψ'_* E)` are the supports of
`T` and `T'`. A divisor `ψ_* D` is Cartier on an open `V` when its restriction
`Mori.DivisorWithCoeffs.restrictOpen V (ψ_* D)` to the open subscheme `V` is Cartier
(`Mori.Divisor.IsCartier`).

[BCHM] works in the setting of log terminal models of purely log terminal pairs, with adjunction
boundaries on `T` and `T'`. `exists_isCartier_restrictOpen_transformDivisor` assumes only that
`ψ` and `ψ'` are birational contractions over a common base `U` and that `ψ'` agrees with `ψ` near
`E`. In place of normal varieties, `X` is integral and separated, and `Z`, `Z'` are integral,
separated, locally Noetherian and normal, which are the hypotheses of
`BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.AgreesNear

open MMP.Mori

/-- An open immersion preserves the coheight of points. -/
private theorem coheight_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    (x : A) : Order.coheight (f x) = Order.coheight x := by
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- Under an open immersion, a prime divisor goes to a prime divisor with the image generic
point. -/
private theorem exists_primeDivisor_genericPoint_eq {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (P : MMP.Mori.PrimeDivisor A) :
    ∃ Q : MMP.Mori.PrimeDivisor B, f P.genericPoint = Q.genericPoint := by
  have hco : Order.coheight (f P.genericPoint) = 1 := by
    rw [coheight_of_isOpenImmersion f, P.coheight_genericPoint]
  exact ⟨PrimeDivisor.ofCoheightOne _ hco, (PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm⟩

/-- The coefficient of the transform of a divisor under an isomorphism `f` at `Q` is the
coefficient at `P` with `f η_P = η_Q`. -/
private theorem transformDivisor_iso_apply {A B : Scheme.{u}} [IsReduced A]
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

/-- A point lies in the support of the transform under an isomorphism of a divisor exactly when its
preimage lies in the support of the divisor. -/
private theorem mem_supp_transformDivisor_iso_iff {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (x : A) :
    f x ∈ (Mori.RationalMap.transformDivisor f.toRationalMap T).supp ↔ x ∈ T.supp := by
  have key : ∀ (P : Mori.PrimeDivisor A) (x : A),
      x ∈ P.support ↔ f x ∈ closure {f P.genericPoint} := by
    intro P x
    rw [PrimeDivisor.support_eq_closure,
      ← Set.image_singleton (f := f) (a := P.genericPoint)]
    have := f.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image
      ({P.genericPoint} : Set A)
    rw [this]
    rfl
  rw [DivisorWithCoeffs.mem_supp_iff, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq (inv f) Q
    have hPQ : f P.genericPoint = Q.genericPoint := by
      rw [← hP, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    refine ⟨P, ?_, (key P x).mpr ?_⟩
    · rwa [DivisorWithCoeffs.coeff_apply, ← transformDivisor_iso_apply f T P Q hPQ]
    · rw [hPQ]
      rwa [PrimeDivisor.support_eq_closure] at hx
  · rintro ⟨P, hP, hx⟩
    obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_eq f P
    refine ⟨Q, ?_, ?_⟩
    · rwa [DivisorWithCoeffs.coeff_apply, transformDivisor_iso_apply f T P Q hQ]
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

/-- Let `h : A ⟶ B` be an open immersion of integral normal Noetherian schemes, `C` a Cartier
divisor on `B` and `C'` a divisor on `A` whose coefficient at a prime divisor `E` is the
coefficient of `C` at every prime divisor `F` with `h η_E = η_F`. Then `C'` is Cartier. -/
private theorem isCartier_of_forall_coeff_eq {A B : Scheme.{u}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    (h : A ⟶ B) [IsOpenImmersion h] {C : Divisor B} (hC : C.IsCartier) {C' : Divisor A}
    (hcoef : ∀ (E : Mori.PrimeDivisor A) (F : Mori.PrimeDivisor B),
      h E.genericPoint = F.genericPoint → C'.coeff E = C.coeff F) : C'.IsCartier := by
  haveI : IsDominant h := ⟨h.isOpenEmbedding.isOpen_range.dense
    ⟨_, ⟨(Classical.arbitrary A), rfl⟩⟩⟩
  intro x
  obtain ⟨V, hxV, φ, hφ⟩ := hC (h x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap h)).2 hg)
  refine ⟨h ⁻¹ᵁ V, hxV, φ', fun E hE => ?_⟩
  obtain ⟨F, hF⟩ := exists_primeDivisor_genericPoint_eq h E
  have hEV : E.genericPoint ∈ h ⁻¹ᵁ V := (E.genericPoint_mem_iff (h ⁻¹ᵁ V)).mpr hE
  have hFV : F.genericPoint ∈ V := hF ▸ hEV
  rw [hcoef E F hF, hφ F ((F.genericPoint_mem_iff V).mp hFV), hφg, hφ']
  haveI : IsIso (h.stalkMap E.genericPoint) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap h E.genericPoint
  exact (MMP.Positivity.ord_functionFieldMap_of_isIso h E F hF g).symm

/-- **Agreement transports Cartier divisors near a divisor.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'`
be birational contractions over `U` such that `ψ'` agrees with `ψ` near a divisor `E` on `X`. If
`D` is a divisor on `X` such that `ψ_* D` is Cartier on an open neighbourhood of `Supp (ψ_* E)`,
then `ψ'_* D` is Cartier on an open neighbourhood of `Supp (ψ'_* E)`. -/
@[mmp "lem_bnv_plt_transport_cartier"]
public theorem exists_isCartier_restrictOpen_transformDivisor
    {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    {R : Type*} [AddCommMonoid R] {E : DivisorWithCoeffs R X}
    (hagree : AgreesNear ψ ψ' E)
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {D : Divisor X}
    (hD : ∃ V : Z.Opens, ((Mori.RationalMap.transformDivisor ψ E).supp : Set Z) ⊆ V ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V (Mori.RationalMap.transformDivisor ψ D))) :
    ∃ V' : Z'.Opens, ((Mori.RationalMap.transformDivisor ψ' E).supp : Set Z') ⊆ V' ∧
      Divisor.IsCartier
        (DivisorWithCoeffs.restrictOpen V' (Mori.RationalMap.transformDivisor ψ' D)) := by
  classical
  obtain ⟨χ, hχ, O, O', hO, hO', ι, g, hg, hOg, hcomm⟩ := hagree
  obtain ⟨V, hEV, hDV⟩ := hD
  have hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι := ⟨g, hg, hOg, hcomm⟩
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hagE := MMP.BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι E
  have hagD := MMP.BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι D
  let W : O.toScheme.Opens := O.ι ⁻¹ᵁ V
  let V' : Z'.Opens := O'.ι ''ᵁ (ι.hom ''ᵁ W)
  have hmem : ∀ y0 : O'.toScheme, O'.ι y0 ∈ V' ↔ O.ι (ι.inv y0) ∈ V := by
    intro y0
    constructor
    · intro h
      obtain ⟨y1, ⟨w, hw, rfl⟩, h1⟩ := h
      have := O'.ι.isOpenEmbedding.injective h1
      subst this
      have e : ι.inv (ι.hom w) = w := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      have : O.ι (ι.inv (ι.hom w)) ∈ V := by rw [e]; exact hw
      exact this
    · intro h
      have e : ι.hom (ι.inv y0) = y0 := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      exact ⟨y0, ⟨ι.inv y0, h, e⟩, rfl⟩
  refine ⟨V', ?_, ?_⟩
  · intro y hy
    obtain ⟨y0, rfl⟩ : y ∈ Set.range O'.ι := by
      rw [Scheme.Opens.range_ι]
      exact hO' hy
    refine (hmem y0).mpr ?_
    have h1 : y0 ∈
        (DivisorWithCoeffs.restrictOpen O' (Mori.RationalMap.transformDivisor ψ' E)).supp :=
      (mem_supp_restrictOpen_iff O' _ y0).mpr hy
    rw [← hagE] at h1
    have h2 := (mem_supp_transformDivisor_iso_iff ι.hom
      (DivisorWithCoeffs.restrictOpen O (Mori.RationalMap.transformDivisor ψ E)) (ι.inv y0))
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id] at h2
    exact hEV ((mem_supp_restrictOpen_iff O _ _).mp (h2.mp h1))
  · by_cases hne : Nonempty V'.toScheme
    swap
    · exact fun x => (hne ⟨x⟩).elim
    haveI := hne
    obtain ⟨y1⟩ := hne
    have hrange : Set.range V'.ι ⊆ Set.range O'.ι := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      rintro y ⟨y2, -, rfl⟩
      exact y2.2
    let q : V'.toScheme ⟶ O'.toScheme := IsOpenImmersion.lift O'.ι V'.ι hrange
    have hq : q ≫ O'.ι = V'.ι := IsOpenImmersion.lift_fac _ _ _
    have hqy : ∀ y : V'.toScheme, O'.ι (q y) = V'.ι y := fun y => by
      rw [← Scheme.Hom.comp_apply, hq]
    have hr : Set.range (q ≫ ι.inv ≫ O.ι) ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      have h1 : O'.ι (q y) ∈ V' := by rw [hqy]; exact y.2
      exact (hmem (q y)).mp h1
    let hh : V'.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (q ≫ ι.inv ≫ O.ι) hr
    have hhf : hh ≫ V.ι = q ≫ ι.inv ≫ O.ι := IsOpenImmersion.lift_fac _ _ _
    have hcoef : ∀ (E : Mori.PrimeDivisor V'.toScheme) (F : Mori.PrimeDivisor V.toScheme),
        hh E.genericPoint = F.genericPoint →
        (DivisorWithCoeffs.restrictOpen V' (Mori.RationalMap.transformDivisor ψ' D)).coeff E =
        (DivisorWithCoeffs.restrictOpen V (Mori.RationalMap.transformDivisor ψ D)).coeff F := by
      intro E F hEF
      obtain ⟨Q', hQ'⟩ := exists_primeDivisor_genericPoint_eq q E
      obtain ⟨P0, hP0⟩ := exists_primeDivisor_genericPoint_eq ι.inv Q'
      have hP0' : ι.hom P0.genericPoint = Q'.genericPoint := by
        rw [← hP0, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      have key := DFunLike.congr_fun hagD Q'
      rw [transformDivisor_iso_apply ι.hom _ P0 Q' hP0'] at key
      have e1 : OpenWeilRestriction.primeDivisorMap O'.ι Q' =
          OpenWeilRestriction.primeDivisorMap V'.ι E := by
        refine PrimeDivisor.genericPoint_injective ?_
        rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
          OpenWeilRestriction.genericPoint_primeDivisorMap]
        exact (congrArg O'.ι hQ'.symm).trans (hqy E.genericPoint)
      have e2 : OpenWeilRestriction.primeDivisorMap O.ι P0 =
          OpenWeilRestriction.primeDivisorMap V.ι F := by
        refine PrimeDivisor.genericPoint_injective ?_
        rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
          OpenWeilRestriction.genericPoint_primeDivisorMap]
        have h3 : O.ι (ι.inv (q E.genericPoint)) = V.ι (hh E.genericPoint) := by
          rw [← Scheme.Hom.comp_apply hh V.ι, hhf]; rfl
        calc O.ι P0.genericPoint = O.ι (ι.inv Q'.genericPoint) := congrArg O.ι hP0.symm
          _ = O.ι (ι.inv (q E.genericPoint)) := congrArg (fun a => O.ι (ι.inv a)) hQ'.symm
          _ = V.ι (hh E.genericPoint) := h3
          _ = V.ι F.genericPoint := congrArg V.ι hEF
      show (Mori.RationalMap.transformDivisor ψ' D).coeff
          (OpenWeilRestriction.primeDivisorMap V'.ι E) =
        (Mori.RationalMap.transformDivisor ψ D).coeff
          (OpenWeilRestriction.primeDivisorMap V.ι F)
      rw [← e1, ← e2]
      exact key.symm
    haveI : Nonempty V.toScheme := ⟨hh y1⟩
    exact isCartier_of_forall_coeff_eq hh hDV hcoef

end MMP.BCHM.RationalMap.AgreesNear

end
