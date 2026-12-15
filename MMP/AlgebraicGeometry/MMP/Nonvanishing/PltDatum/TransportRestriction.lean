module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.TransportAdjunction
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearPushforward
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Divisor.PushforwardDivisorialSheafIso
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Agreement of birational contractions transports restricted divisorial sheaves

Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational contractions over a base `U`, and let
`χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'` restrict to an isomorphism `ι : O ≅ O'` of opens. Let
`i : T ⟶ Z` and `i' : T' ⟶ Z'` be morphisms factoring through `O` and `O'` by `j` and `j'`, and
let `τ : T ⟶ T'` satisfy `τ ≫ j' = j ≫ ι`. Then for every divisor `D` on `X` there is an
isomorphism `τ^*(i'^* 𝒪_{Z'}(ψ'_* D)) ≅ i^* 𝒪_Z(ψ_* D)`.

By `transformDivisor_restrictOpen_transformDivisor_of_comp_eq`, the divisors `ψ_* D` and `ψ'_* D`
satisfy `ι_*((ψ_* D)|_O) = (ψ'_* D)|_{O'}`, so `ι`, an isomorphism compatible with the function
fields, identifies `ι^* 𝒪_{O'}(ψ'_* D)` with `𝒪_O(ψ_* D)`. As `i` and `i'` factor through `O` and
`O'` and `ι ∘ j = j' ∘ τ`, pulling back to `T` gives
`τ^* i'^* 𝒪_{Z'}(ψ'_* D) ≅ j^* ι^* 𝒪_{O'}(ψ'_* D) ≅ j^* 𝒪_O(ψ_* D) ≅ i^* 𝒪_Z(ψ_* D)`.

## Main results

* `nonempty_pullback_divisorialSheaf_transformDivisor_iso_of_comp_eq`:
  `τ^*(i'^* 𝒪_{Z'}(ψ'_* D)) ≅ i^* 𝒪_Z(ψ_* D)`.

## Implementation notes

The divisorial sheaf `𝒪_Z(E)` is `Mori.Divisor.divisorialSheaf`, the pull-back of `𝒪`-modules is
`AlgebraicGeometry.Scheme.Modules.pullback`, and the push-forward `ψ_*` is
`Mori.RationalMap.transformDivisor`. The restriction of `χ` to `ι : O ≅ O'` is given by a
partial map `g` representing `χ`, with domain containing `O`, whose restriction to `O` is `ι`
followed by the inclusion of `O'`. The compatibility of `τ` with `ι` is given by factorizations
`j`, `j'` of `i`, `i'` through `O`, `O'` with `τ ≫ j' = j ≫ ι`.

In [BCHM], `ψ` and `ψ'` are log terminal models of a purely log terminal pair with boundary
component `S`, agreeing near `S`; `T = ψ_* S` and `T' = ψ'_* S` carry their reduced structures, `τ`
is an isomorphism, and `ψ_* D` is Cartier on a neighbourhood of `T`. Divisorial sheaves of every
Weil divisor are identified along an open immersion and along an isomorphism, and pulling back
along `j` and `τ` works for any schemes `T`, `T'`, so
`nonempty_pullback_divisorialSheaf_transformDivisor_iso_of_comp_eq` is stated for birational
contractions over an arbitrary base and arbitrary `i`, `i'`, `τ` with `τ ≫ j' = j ≫ ι`. In [BCHM],
`i = T.idealSheaf.subschemeι`, `i' = T'.idealSheaf.subschemeι` and `τ` is the isomorphism of the
reduced subschemes.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- For an isomorphism `f : A ≅ B` of schemes, pull-back of `𝒪`-modules along `f` is push-forward
along the inverse. -/
private noncomputable def pullbackIsoPushforwardInv {A B : Scheme.{u}} (f : A ≅ B) :
    Scheme.Modules.pullback f.hom ≅ Scheme.Modules.pushforward f.inv := by
  let η : 𝟭 B.Modules ≅ Scheme.Modules.pushforward f.inv ⋙ Scheme.Modules.pushforward f.hom :=
    (Scheme.Modules.pushforwardId B).symm ≪≫
      Scheme.Modules.pushforwardCongr (f.inv_hom_id).symm ≪≫
      (Scheme.Modules.pushforwardComp f.inv f.hom).symm
  let ε : Scheme.Modules.pushforward f.hom ⋙ Scheme.Modules.pushforward f.inv ≅ 𝟭 A.Modules :=
    (Scheme.Modules.pushforwardComp f.hom f.inv) ≪≫
      Scheme.Modules.pushforwardCongr f.hom_inv_id ≪≫ Scheme.Modules.pushforwardId A
  haveI : (Scheme.Modules.pushforward f.inv).IsEquivalence :=
    Functor.IsEquivalence.mk' (Scheme.Modules.pushforward f.hom) η ε
  let e := (Scheme.Modules.pushforward f.inv).asEquivalence
  let iso : e.inverse ≅ Scheme.Modules.pushforward f.hom :=
    e.inverse.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft e.inverse η ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _
  exact Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction f.hom)
    (Adjunction.ofNatIsoRight e.toAdjunction iso)

/-- An isomorphism of schemes preserves the coheight of points. -/
private theorem coheight_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    Order.coheight (f x) = Order.coheight x := by
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- Under an isomorphism of schemes, a prime divisor goes to the prime divisor whose generic point
is the image of its generic point. -/
private theorem exists_primeDivisor_genericPoint_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (P : Mori.PrimeDivisor A) : ∃ Q : Mori.PrimeDivisor B, f P.genericPoint = Q.genericPoint := by
  have hco : Order.coheight (f P.genericPoint) = 1 := by
    rw [coheight_of_isIso f, P.coheight_genericPoint]
  exact ⟨PrimeDivisor.ofCoheightOne _ hco, (PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm⟩

/-- The coefficient of the transform of a divisor under an isomorphism `f` at `Q` is the
coefficient at `P` with `f η_P = η_Q`. -/
private theorem transformDivisor_iso_apply {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (P : Mori.PrimeDivisor A) (Q : Mori.PrimeDivisor B)
    (hPQ : f P.genericPoint = Q.genericPoint) :
    Mori.RationalMap.transformDivisor f.toRationalMap T Q = T P :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f P Q).mpr hPQ)
    (fun E' hE' => by
      have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' Q).mp hE'
      exact PrimeDivisor.genericPoint_injective
        (f.isOpenEmbedding.injective (h.trans hPQ.symm))) _

/-- On an integral scheme, the restriction of the germ at the generic point of a section over `O`
to `𝒦_X(O)` is the image of the section. -/
private theorem rho_germ {X : Scheme.{u}} [IsIntegral X] (O : X.Opens) (h : genericPoint X ∈ O)
    (s : Γ(X, O)) :
    restrictFunctionField X O (X.presheaf.germ O (genericPoint X) h s) =
      algebraMap Γ(X, O) _ s := by
  funext Z
  have hZ : componentGenericPoint X Z.1 ∈ O := Z.2
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    O s h Z.1 hZ
  change ((rationalFunctionsEquivFunctionField X).symm _ ) Z.1 = X.presheaf.germ O _ hZ s
  exact this

/-- The map of function fields of a dominant morphism is computed on germs at the generic point. -/
private theorem functionFieldMap_germ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] (U : Y.Opens) (hU : genericPoint Y ∈ U)
    (hU' : genericPoint X ∈ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    functionFieldMap g (Y.presheaf.germ U (genericPoint Y) hU s) =
      X.presheaf.germ (g ⁻¹ᵁ U) (genericPoint X) hU' (g.app U s) := by
  have hg : g (genericPoint X) ∈ U := hU'
  rw [functionFieldMap, CommRingCat.comp_apply, TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hU _]
  erw [Scheme.Hom.germ_stalkMap_apply]

section Iso

variable {A B : Scheme.{u}} [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A]
  [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]

/-- The isomorphism `K(B) ≃ K(A)` of function fields induced by an isomorphism `f : A ≅ B`. -/
private noncomputable def funFieldEquiv (f : A ≅ B) : B.functionField ≃+* A.functionField :=
  RingEquiv.ofBijective (functionFieldMap f.hom) (by
    haveI : IsOpenImmersion (⊤ : A.Opens).ι := inferInstance
    exact functionFieldMap_bijective_of_isOpenImmersion f.hom ⊤ ⟨genericPoint A, trivial⟩)

/-- For an isomorphism `f : A ≅ B` and a section `r` over `V`, some rational function on `B`
restricts to the image of `f.inv.app V r` over `f.inv ⁻¹ᵁ V`, and its image under
`funFieldEquiv f` restricts to the image of `r` over `V`. -/
private theorem exists_rho_eq_of_iso (f : A ≅ B) (V : A.Opens) (r : Γ(A, V)) :
    ∃ c : B.functionField,
      restrictFunctionField B (f.inv ⁻¹ᵁ V) c =
        algebraMap Γ(B, f.inv ⁻¹ᵁ V) _ (f.inv.app V r) ∧
      restrictFunctionField A ((𝟙 A) ⁻¹ᵁ V) (funFieldEquiv f c) =
        algebraMap Γ(A, (𝟙 A) ⁻¹ᵁ V) _ ((𝟙 A : A ⟶ A).app V r) := by
  by_cases hV : genericPoint A ∈ V
  · have hW : genericPoint B ∈ f.inv ⁻¹ᵁ V := by
      change f.inv (genericPoint B) ∈ V
      rwa [map_genericPoint_of_isDominant]
    refine ⟨B.presheaf.germ _ (genericPoint B) hW (f.inv.app V r), rho_germ _ hW _, ?_⟩
    have hW' : genericPoint A ∈ f.hom ⁻¹ᵁ (f.inv ⁻¹ᵁ V) := by
      change f.inv (f.hom (genericPoint A)) ∈ V
      rwa [map_genericPoint_of_isDominant, map_genericPoint_of_isDominant]
    have e1 : funFieldEquiv f (B.presheaf.germ _ (genericPoint B) hW (f.inv.app V r)) =
        A.presheaf.germ (f.hom ⁻¹ᵁ (f.inv ⁻¹ᵁ V)) (genericPoint A) hW'
          (f.hom.app _ (f.inv.app V r)) :=
      functionFieldMap_germ f.hom _ hW hW' _
    rw [e1]
    have e2 := congrArg (fun φ => φ r) (Scheme.Hom.congr_app f.hom_inv_id V)
    rw [Scheme.Hom.comp_app, ConcreteCategory.comp_apply] at e2
    erw [e2, TopCat.Presheaf.germ_res_apply]
    exact rho_germ _ hV _
  · have h1 : genericPoint B ∉ f.inv ⁻¹ᵁ V := fun h => hV (by
      change f.inv (genericPoint B) ∈ V at h
      rwa [map_genericPoint_of_isDominant] at h)
    haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
      _ h1
    haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
      ((𝟙 A) ⁻¹ᵁ V) hV
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- If `E'` has the coefficient of `E` at `P` along the prime divisor whose generic point is
`f(η_P)`, then a rational function `c` on `B` lies in `𝒪_B(E')(f.inv ⁻¹ᵁ V)` if and only if
`funFieldEquiv f c` lies in `𝒪_A(E)(V)`. -/
private theorem rho_mem_iff_of_iso (f : A ≅ B) (E : Divisor A) (E' : Divisor B)
    (h : ∀ (P : Mori.PrimeDivisor A) (Q : Mori.PrimeDivisor B),
      f.hom P.genericPoint = Q.genericPoint → E'.coeff Q = E.coeff P)
    (V : A.Opens) (c : B.functionField) :
    restrictFunctionField B (f.inv ⁻¹ᵁ V) c ∈
        E'.divisorialSubmodule (f.inv ⁻¹ᵁ V) ↔
      restrictFunctionField A ((𝟙 A) ⁻¹ᵁ V) (funFieldEquiv f c) ∈
        E.divisorialSubmodule ((𝟙 A) ⁻¹ᵁ V) := by
  refine (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' E'
    (f.inv ⁻¹ᵁ V) c).trans (Iff.trans ?_
    (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' E ((𝟙 A) ⁻¹ᵁ V)
      (funFieldEquiv f c)).symm)
  have hord : ∀ (P : Mori.PrimeDivisor A) (Q : Mori.PrimeDivisor B),
      f.hom P.genericPoint = Q.genericPoint →
      A.ord (funFieldEquiv f c) P.genericPoint = B.ord c Q.genericPoint := fun P Q hPQ =>
    f.hom.ord_functionFieldMap_of_mem_preimage ⊤ P trivial Q hPQ.symm c
  have h0 : funFieldEquiv f c = 0 ↔ c = 0 := (funFieldEquiv f).map_eq_zero_iff
  constructor
  · intro H P hP
    obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_eq f.hom P
    have hPV : P.genericPoint ∈ V := (P.genericPoint_mem_iff V).mpr hP
    have hQV : (Q.support ∩ (f.inv ⁻¹ᵁ V : B.Opens)).Nonempty := by
      rw [← PrimeDivisor.genericPoint_mem_iff]
      change f.inv Q.genericPoint ∈ V
      rw [← hQ, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      exact hPV
    rcases H Q hQV with h1 | h1
    · exact Or.inl (h0.mpr h1)
    · right
      rw [hord P Q hQ, ← h P Q hQ]
      exact h1
  · intro H Q hQ
    obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq f.inv Q
    have hPQ : f.hom P.genericPoint = Q.genericPoint := by
      rw [← hP, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    have hQV : Q.genericPoint ∈ (f.inv ⁻¹ᵁ V : B.Opens) := (Q.genericPoint_mem_iff _).mpr hQ
    have hPV : (P.support ∩ ((𝟙 A) ⁻¹ᵁ V : A.Opens)).Nonempty := by
      rw [← PrimeDivisor.genericPoint_mem_iff]
      change P.genericPoint ∈ V
      change f.inv Q.genericPoint ∈ V at hQV
      rwa [hP] at hQV
    rcases H P hPV with h1 | h1
    · exact Or.inl (h0.mp h1)
    · right
      rw [← hord P Q hPQ, h P Q hPQ]
      exact h1

/-- **Divisorial sheaves are transported by an isomorphism.** If `f : A ≅ B` is an isomorphism of
integral locally Noetherian normal schemes and `E'` is the divisor on `B` with the coefficient of
`E` at the prime divisor `P` along the prime divisor `f(P)`, then `f^* 𝒪_B(E') ≅ 𝒪_A(E)`. -/
private theorem nonempty_pullback_divisorialSheaf_iso_of_iso (f : A ≅ B) (E : Divisor A)
    (E' : Divisor B)
    (h : ∀ (P : Mori.PrimeDivisor A) (Q : Mori.PrimeDivisor B),
      f.hom P.genericPoint = Q.genericPoint → E'.coeff Q = E.coeff P) :
    Nonempty ((Scheme.Modules.pullback f.hom).obj E'.divisorialSheaf ≅ E.divisorialSheaf) := by
  obtain ⟨e⟩ := nonempty_iso_pushforward_divisorialSheaf
    (X := B) (Y := A) (S := A) f.inv (𝟙 A) (by rw [map_genericPoint_of_isDominant]; rfl) E' E
    (funFieldEquiv f) (exists_rho_eq_of_iso f) (rho_mem_iff_of_iso f E E' h)
  exact ⟨(pullbackIsoPushforwardInv f).app _ ≪≫ e ≪≫ (Scheme.Modules.pushforwardId A).app _⟩

end Iso

/-- Sections of a module over an empty scheme form a trivial group. -/
private theorem subsingleton_sections_of_isEmpty {X : Scheme.{u}} [IsEmpty X] (M : X.Modules)
    (U : X.Opens) : Subsingleton Γ(M, U) := by
  have hU : U = ⊥ := by
    ext x; exact (IsEmpty.false x).elim
  have h := TopCat.Sheaf.isTerminalOfEqEmpty (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf _ X) hU
  exact AddCommGrpCat.isZero_iff_subsingleton.mp h.isZero

/-- Any two modules over an empty scheme are isomorphic. -/
private theorem nonempty_iso_of_isEmpty {X : Scheme.{u}} [IsEmpty X] (M N : X.Modules) :
    Nonempty (M ≅ N) := by
  have : IsIso (0 : M ⟶ N) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    haveI := subsingleton_sections_of_isEmpty M V
    haveI := subsingleton_sections_of_isEmpty N V
    exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨asIso (0 : M ⟶ N)⟩

/-- **Agreement transports restricted divisorial sheaves.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be
birational contractions over `U`, and let `χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'` restrict to an
isomorphism `ι : O ≅ O'` of opens. Let `i : T ⟶ Z` and `i' : T' ⟶ Z'` factor through `O` and
`O'` by `j` and `j'`, and let `τ : T ⟶ T'` satisfy `τ ≫ j' = j ≫ ι`. Then for every divisor `D`
on `X`, `τ^*(i'^* 𝒪_{Z'}(ψ'_* D)) ≅ i^* 𝒪_Z(ψ_* D)`. -/
@[mmp "lem_bnv_plt_transport_restriction"]
public theorem nonempty_pullback_divisorialSheaf_transformDivisor_iso_of_comp_eq
    {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {O : Z.Opens} {O' : Z'.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    {T T' : Scheme.{u}} (i : T ⟶ Z) (i' : T' ⟶ Z') (τ : T ⟶ T')
    (j : T ⟶ O.toScheme) (j' : T' ⟶ O'.toScheme)
    (hj : j ≫ O.ι = i) (hj' : j' ≫ O'.ι = i') (hτ : τ ≫ j' = j ≫ ι.hom)
    (D : Divisor X) :
    Nonempty ((Scheme.Modules.pullback τ).obj ((Scheme.Modules.pullback i').obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ' D))) ≅
      (Scheme.Modules.pullback i).obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ D))) := by
  classical
  by_cases hO : Nonempty O
  swap
  · haveI : IsEmpty T := ⟨fun t => hO ⟨j t⟩⟩
    exact nonempty_iso_of_isEmpty _ _
  haveI : Nonempty O' := ⟨ι.hom hO.some⟩
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (Z' ↘ ⊤_ Scheme) := inferInstance
  have hag := transformDivisor_restrictOpen_transformDivisor_of_comp_eq hψ hψ' hχ ι hι D
  have hcoeff : ∀ (P : Mori.PrimeDivisor O.toScheme) (Q : Mori.PrimeDivisor O'.toScheme),
      ι.hom P.genericPoint = Q.genericPoint →
        (DivisorWithCoeffs.restrictOpen O' (Mori.RationalMap.transformDivisor ψ' D)).coeff Q =
          (DivisorWithCoeffs.restrictOpen O (Mori.RationalMap.transformDivisor ψ D)).coeff P := by
    intro P Q hPQ
    rw [← hag, DivisorWithCoeffs.coeff_apply]
    exact transformDivisor_iso_apply ι.hom _ P Q hPQ
  obtain ⟨e₁⟩ := nonempty_pullback_divisorialSheaf_iso_of_iso ι _ _ hcoeff
  let M := Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ D)
  let M' := Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ' D)
  let Φ : (Scheme.Modules.pullback ι.hom).obj ((Scheme.Modules.pullback O'.ι).obj M') ≅
      (Scheme.Modules.pullback O.ι).obj M :=
    (Scheme.Modules.pullback ι.hom).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback O'.ι).app M').symm ≪≫
    (Scheme.Modules.pullback ι.hom).mapIso
      (Divisor.divisorialSheafRestrictOpenIso (Mori.RationalMap.transformDivisor ψ' D) O').symm ≪≫
    e₁ ≪≫ Divisor.divisorialSheafRestrictOpenIso (Mori.RationalMap.transformDivisor ψ D) O ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback O.ι).app M
  have hcomm : τ ≫ i' = j ≫ (ι.hom ≫ O'.ι) := by
    rw [← hj', ← Category.assoc, hτ, Category.assoc]
  exact ⟨(Scheme.Modules.pullbackComp τ i').app M' ≪≫
    (Scheme.Modules.pullbackCongr hcomm).app M' ≪≫
    ((Scheme.Modules.pullbackComp j (ι.hom ≫ O'.ι)).app M').symm ≪≫
    (Scheme.Modules.pullback j).mapIso ((Scheme.Modules.pullbackComp ι.hom O'.ι).app M').symm ≪≫
    (Scheme.Modules.pullback j).mapIso Φ ≪≫
    (Scheme.Modules.pullbackComp j O.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr hj).app M⟩

end MMP.BCHM.RationalMap

end
