module
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders

/-!
# Products of pulled-back sections on a fibre product over a field

Let `κ` be a field, `Y i ⟶ Spec κ` (`i : ι`, `ι` finite) integral normal locally noetherian
`κ`-schemes with fibre product `W = ∏_κ Y i` and dominant projections `p_i : W ⟶ Y i`, and assume
`W` integral, normal, locally noetherian and quasi-compact. For Cartier divisors `N i` on `Y i`
put `H i = H⁰(Y i, 𝒪(N i))` and `H = H⁰(W, 𝒪(∑ᵢ pᵢ^* N i))`, `κ`-subspaces of the function fields.
For `uᵢ ∈ H i` the product `∏ᵢ pᵢ^* uᵢ` of the pulled-back rational functions lies in `H`, and
`(uᵢ)ᵢ ↦ ∏ᵢ pᵢ^* uᵢ` is `κ`-multilinear: since `div(uᵢ) + N i ≥ 0`, and pull-back of Cartier
divisors along the dominant `pᵢ` is additive, preserves effectivity and commutes with principal
divisors, `div(∏ᵢ pᵢ^* uᵢ) + ∑ᵢ pᵢ^* N i = ∑ᵢ pᵢ^* (div uᵢ + N i) ≥ 0`.

## Main results

* `Mori.Divisor.exists_multilinearMap_divisorialSubmodule_sum_pullback_prod`: the map
  `(uᵢ)ᵢ ↦ ∏ᵢ pᵢ^* uᵢ` is a `κ`-multilinear map from the `H i` into `H`.

## Implementation notes

* The fibre product is `Limits.widePullback (Spec κ) Y f`, with projections
  `Limits.WidePullback.π f i` and structure morphism `Limits.WidePullback.base f`; the fibre power
  of a single `g : Z ⟶ Spec κ` is `Y = fun _ : Fin s => Z`, `f = fun _ => g`.
* `H i` and `H` are the global sections `Mori.Divisor.divisorialSubmodule … ⊤`, on which `κ` acts
  through `Mori.scalarsToGlobalSections`. The pull-back `pᵢ^* u` of a rational function is
  `functionFieldMap pᵢ`, read through the identification of rational functions with the function
  field of an integral scheme.
* Membership and multilinearity are recorded together as a `κ`-multilinear map into `H` whose
  values, read in the function field of `W`, are the products `∏ᵢ pᵢ^* uᵢ`.
* [Ambro2004] states this for the fibre power of a proper normal integral `κ`-scheme and a
  single Cartier divisor; properness is not needed, and the factors and divisors may differ.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace MMP.Mori.Divisor

/-- An element of the local ring at a point of codimension one has nonnegative order there. -/
private theorem ord_algebraMap_nonneg' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {x : X} (hx : Order.coheight x = 1) (a : X.presheaf.stalk x)
    (ha : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0) :
    0 ≤ X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x := by
  rw [Scheme.le_ord_iff hx ha]
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  change _ ≤ Ring.ordFrac (X.presheaf.stalk x) _
  rw [Ring.ordFrac_eq_ord _ ha0]
  have hnz : a ∈ nonZeroDivisors (X.presheaf.stalk x) := mem_nonZeroDivisors_of_ne_zero ha0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  simp only [Ring.ordMonoidWithZeroHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hnz, if_true,
    ← hn]
  simp only [ENat.recTopCoe_coe, WithZero.one_le_coe]
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by exact_mod_cast Nat.zero_le n))

/-- If `h ∈ k(Y)` has nonnegative order along every prime divisor meeting an open `W ∋ φ(η_F)`,
then `φ^*h` has nonnegative order along `F`. -/
private theorem ord_functionFieldMap_nonneg' {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (φ : X ⟶ Y) [IsDominant φ] (F : MMP.Mori.PrimeDivisor X) (W : Y.Opens)
    (hW : φ F.genericPoint ∈ W) (h : Y.functionField)
    (hpos : ∀ P : MMP.Mori.PrimeDivisor Y, (P.support ∩ W).Nonempty →
      h = 0 ∨ 0 ≤ Y.ord h P.genericPoint) :
    functionFieldMap φ h = 0 ∨ 0 ≤ X.ord (functionFieldMap φ h) F.genericPoint := by
  have hsec := (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'
      (0 : MMP.Mori.Divisor Y) W h).mpr fun P hP => by
    simpa only [DivisorWithCoeffs.coeff_zero, neg_zero] using hpos P hP
  obtain ⟨Z, hyZ⟩ := exists_mem_irreducibleComponents (φ F.genericPoint)
  obtain ⟨r, hr⟩ := MMP.Mori.Divisor.IsDivisorialSection.exists_stalk_eq hsec hW hyZ
  have hh : algebraMap (Y.presheaf.stalk (φ F.genericPoint)) Y.functionField r = h := by
    rw [← algebraMap_stalkSpecializes
      ((isGenericPoint_componentGenericPoint Y Z).specializes hyZ) r]
    change (Y.presheaf.stalkSpecializes _).hom ((stalkToRationalFunctions Y hyZ).hom r) = h
    rw [hr]
    exact Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
      Z h
  rw [← hh, functionFieldMap_algebraMap_stalk]
  by_cases h0 : algebraMap (X.presheaf.stalk F.genericPoint) X.functionField
      ((φ.stalkMap F.genericPoint).hom r) = 0
  · exact Or.inl h0
  · exact Or.inr (ord_algebraMap_nonneg' F.coheight_genericPoint _ h0)

/-- **One factor.** If `g ∈ k(Y)` is a section of `𝒪_Y(B)` for a Cartier divisor `B`, then `φ^*g`
is a section of `𝒪_X(φ^*B)`, coefficientwise. -/
private theorem neg_coeff_pullback_le_ord {X Y : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (φ : X ⟶ Y) [IsDominant φ] {B : Divisor Y} (hBc : B.IsCartier)
    (hB : ∀ Z : irreducibleComponents X, φ (componentGenericPoint X Z) ∉ B.supp)
    {g : Y.functionField} (hg0 : g ≠ 0)
    (hg : ∀ P : MMP.Mori.PrimeDivisor Y, -B.coeff P ≤ Y.ord g P.genericPoint)
    (F : MMP.Mori.PrimeDivisor X) :
    -(B.pullback hBc hB).coeff F ≤ X.ord (functionFieldMap φ g) F.genericPoint := by
  obtain ⟨U, hyU, ψ, hψ⟩ := hBc (φ F.genericPoint)
  set ψf := rationalFunctionsEquivFunctionField Y ψ
  have hψf : ψf ≠ 0 := (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have key := ord_functionFieldMap_nonneg' φ F U hyU (g * ψf) fun P hP => by
    right
    have hψP := hψ P hP
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      at hψP
    rw [Scheme.ord_mul hg0 hψf, ← hψP]
    have := hg P
    omega
  have hgm : functionFieldMap φ g ≠ 0 := (map_ne_zero_iff _ (functionFieldMap φ).injective).mpr hg0
  have hψm : functionFieldMap φ ψf ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap φ).injective).mpr hψf
  rcases key with h0 | hle
  · exact absurd h0 (by rw [map_mul]; exact mul_ne_zero hgm hψm)
  rw [map_mul, Scheme.ord_mul hgm hψm,
    ← Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' φ
      (Divisor.isPullback_pullback hBc hB) hψ F hyU] at hle
  omega

/-- The order of a finite product of nonzero rational functions is the sum of the orders. -/
private theorem ord_prod {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {ι : Type}
    (s : Finset ι) (a : ι → X.functionField) (ha : ∀ i ∈ s, a i ≠ 0) (x : X) :
    X.ord (∏ i ∈ s, a i) x = ∑ i ∈ s, X.ord (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.ord_one]
  | insert j s hj ih =>
    have hne : ∏ i ∈ s, a i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      Scheme.ord_mul (ha j (Finset.mem_insert_self _ _)) hne,
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

/-- If each `g i` is zero or a section of `𝒪(N i)` coefficientwise, then `∏ᵢ pᵢ^* g i` is zero or
a section of `𝒪(∑ᵢ pᵢ^* N i)` coefficientwise. -/
private theorem neg_coeff_sum_pullback_le_ord_prod {κ : Type u} [Field κ] {ι : Type} [Fintype ι]
    {Y : ι → Scheme.{u}}
    [∀ i, IsIntegral (Y i)] [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    (f : ∀ i, Y i ⟶ Spec (.of κ)) (N : ∀ i, Divisor (Y i)) (hN : ∀ i, (N i).IsCartier)
    [IsIntegral (widePullback (Spec (.of κ)) Y f)]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) Y f)]
    [IsNormal (widePullback (Spec (.of κ)) Y f)]
    [CompactSpace (widePullback (Spec (.of κ)) Y f : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π f i)]
    (g : ∀ i, (Y i).functionField)
    (hg : ∀ i, g i = 0 ∨ ∀ P : MMP.Mori.PrimeDivisor (Y i), -(N i).coeff P ≤ (Y i).ord (g i) P.genericPoint)
    (F : MMP.Mori.PrimeDivisor (widePullback (Spec (.of κ)) Y f)) :
    ∏ i, functionFieldMap (WidePullback.π f i) (g i) = 0 ∨
      -(∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π f i) (N i) Zc)).coeff F ≤
        (widePullback (Spec (.of κ)) Y f).ord (∏ i, functionFieldMap (WidePullback.π f i) (g i))
          F.genericPoint := by
  by_cases h : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := h
    left
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, map_zero])
  · right
    simp only [not_exists] at h
    have hne : ∀ i, functionFieldMap (WidePullback.π f i) (g i) ≠ 0 := fun i =>
      (map_ne_zero_iff (functionFieldMap (WidePullback.π f i))
        (functionFieldMap (WidePullback.π f i)).injective).mpr (h i)
    rw [ord_prod _ _ fun i _ => hne i]
    have hcoeff : (∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π f i) (N i) Zc)).coeff F = ∑ i, ((N i).pullback (f := WidePullback.π f i) (hN i)
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π f i) (N i) Zc)).coeff F := by
      simp [DivisorWithCoeffs.coeff]
    rw [hcoeff, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ =>
      neg_coeff_pullback_le_ord _ (hN i) _ (h i)
        ((hg i).resolve_left (h i)) F

/-- Global sections of the sheaf of rational functions, read in the function field. -/
private noncomputable abbrev toFF (X : Scheme.{u}) [IsIntegral X] :
    (rationalFunctionsPresheaf X).obj (op ⊤) ≃+* X.functionField :=
  (rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X)

/-- Membership of a global rational function in `𝒪_X(D)(X)`, coefficientwise. -/
private theorem mem_divisorialSubmodule_top_iff' {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X)
    (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    x ∈ D.divisorialSubmodule ⊤ ↔
      ∀ E : MMP.Mori.PrimeDivisor X,
        toFF X x = 0 ∨ -D.coeff E ≤ X.ord (toFF X x) E.genericPoint := by
  have key := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' D ⊤ (toFF X x)
  have hid : ∀ y, (rationalFunctionsPresheaf X).map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op y
      = y := fun y => by
    have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [hid] at key
  have hx : (rationalFunctionsPresheafTopEquiv X).symm
      ((rationalFunctionsEquivFunctionField X).symm (toFF X x)) = x := by
    change (rationalFunctionsPresheafTopEquiv X).symm ((rationalFunctionsEquivFunctionField X).symm
      (rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x))) = x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  rw [hx] at key
  have hne : ∀ E : MMP.Mori.PrimeDivisor X,
      (E.support ∩ ((⊤ : X.Opens) : Set X)).Nonempty := fun E => by
    have : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ⟨_, this, trivial⟩
  rw [key]
  exact forall_congr' fun E => ⟨fun h => h (hne E), fun h _ => h⟩

/-- The image of a global section of `𝒪_X` in `K(X)` is its germ at the generic point. -/
private theorem toFF_algebraMap {X : Scheme.{u}} [IsIntegral X] (s : Γ(X, ⊤)) :
    toFF X (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (op ⊤)) s) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [show (rationalFunctionsEquivFunctionField X).symm (toFF X _) = _ from
    RingEquiv.symm_apply_apply _ _]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

private theorem toFF_smul {X : Scheme.{u}} [IsIntegral X] (r : Γ(X, ⊤))
    (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    toFF X (r • x) = X.germToFunctionField ⊤ r * toFF X x := by
  rw [Algebra.smul_def, map_mul, toFF_algebraMap]

/-- The pull-backs of a constant `c ∈ κ` along compatible structure morphisms agree. -/
private theorem functionFieldMap_germ_scalar {κ : Type u} [Field κ] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (sY : Y ⟶ Spec (.of κ)) (φ : X ⟶ Y) [IsDominant φ] (c : κ) :
    functionFieldMap φ (Y.germToFunctionField ⊤ (scalarsToGlobalSections κ sY c)) =
      X.germToFunctionField ⊤ (scalarsToGlobalSections κ (φ ≫ sY) c) := by
  haveI : Nonempty (φ ⁻¹ᵁ (⊤ : Y.Opens)) := ⟨⟨genericPoint X, by simp⟩⟩
  rw [AlgebraicGeometry.functionFieldMap_germToFunctionField_app φ (V := (⊤ : Y.Opens))]
  refine congrArg (ConcreteCategory.hom (X.germToFunctionField ⊤)) ?_
  simp [scalarsToGlobalSections]
  rfl

/-- **The product of pulled-back sections is a section.** Let `f i : Y i ⟶ Spec κ` be a finite
family of integral normal locally noetherian `κ`-schemes whose fibre product `W` is integral,
normal, locally noetherian and quasi-compact, with dominant projections `pᵢ`, and let `N i` be
Cartier divisors on `Y i`. Then `(uᵢ)ᵢ ↦ ∏ᵢ pᵢ^* uᵢ` is a `κ`-multilinear map
`∏ᵢ H⁰(Y i, 𝒪(N i)) → H⁰(W, 𝒪(∑ᵢ pᵢ^* N i))`. -/
@[mmp "lem_msp_power_rank_one_product_mem"]
public theorem exists_multilinearMap_divisorialSubmodule_sum_pullback_prod
    {κ : Type u} [Field κ] {ι : Type} [Fintype ι] {Y : ι → Scheme.{u}}
    [∀ i, IsIntegral (Y i)] [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    (f : ∀ i, Y i ⟶ Spec (.of κ)) (N : ∀ i, Divisor (Y i)) (hN : ∀ i, (N i).IsCartier)
    [IsIntegral (widePullback (Spec (.of κ)) Y f)]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) Y f)]
    [IsNormal (widePullback (Spec (.of κ)) Y f)]
    [CompactSpace (widePullback (Spec (.of κ)) Y f : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π f i)] :
    letI : ∀ i, Module κ ((N i).divisorialSubmodule ⊤) := fun i =>
      Module.compHom _ (scalarsToGlobalSections κ (f i))
    letI : Module κ ((∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π f i) (N i) Zc)).divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base f))
    ∃ Φ : MultilinearMap κ (fun i => (N i).divisorialSubmodule ⊤)
        ((∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
          (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π f i) (N i) Zc)).divisorialSubmodule ⊤),
      ∀ u : ∀ i, (N i).divisorialSubmodule ⊤,
        rationalFunctionsEquivFunctionField _
            (rationalFunctionsPresheafTopEquiv _ (Φ u :
              (rationalFunctionsPresheaf (widePullback (Spec (.of κ)) Y f)).obj (op ⊤))) =
          ∏ i, functionFieldMap (WidePullback.π f i)
            (rationalFunctionsEquivFunctionField (Y i)
              (rationalFunctionsPresheafTopEquiv (Y i)
                (u i : (rationalFunctionsPresheaf (Y i)).obj (op ⊤)))) := by
  classical
  letI : ∀ i, Module κ ((N i).divisorialSubmodule ⊤) := fun i =>
    Module.compHom _ (scalarsToGlobalSections κ (f i))
  letI : Module κ ((∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π f i) (N i) Zc)).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base f))
  let T : ∀ j, (rationalFunctionsPresheaf (Y j)).obj (op ⊤) →+*
      (widePullback (Spec (.of κ)) Y f).functionField := fun j =>
    (functionFieldMap (WidePullback.π f j)).comp (toFF (Y j)).toRingHom
  have hmem : ∀ u : ∀ i, (N i).divisorialSubmodule ⊤,
      (toFF (widePullback (Spec (.of κ)) Y f)).symm (∏ j, T j (u j).1) ∈
        (∑ i, (N i).pullback (f := WidePullback.π f i) (hN i)
          (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π f i) (N i) Zc)).divisorialSubmodule ⊤ := by
    intro u
    rw [mem_divisorialSubmodule_top_iff']
    intro E
    simp only [RingEquiv.apply_symm_apply]
    have hg : ∀ i, toFF (Y i) (u i).1 = 0 ∨ ∀ P : MMP.Mori.PrimeDivisor (Y i),
        -(N i).coeff P ≤ (Y i).ord (toFF (Y i) (u i).1) P.genericPoint := fun i => by
      by_cases h0 : toFF (Y i) (u i).1 = 0
      · exact Or.inl h0
      · exact Or.inr fun P => ((mem_divisorialSubmodule_top_iff' _ _).mp (u i).2 P).resolve_left h0
    exact neg_coeff_sum_pullback_le_ord_prod f N hN (fun i => toFF (Y i) (u i).1) hg E
  have hupd : ∀ [DecidableEq ι] (u : ∀ i, (N i).divisorialSubmodule ⊤) (i : ι)
      (y : (N i).divisorialSubmodule ⊤),
      ∏ j, T j ((Function.update u i y) j).1 =
        T i y.1 * ∏ j ∈ Finset.univ \ {i}, T j (u j).1 := by
    intro _ u i y
    have h1 : ∀ j, T j ((Function.update u i y) j).1 =
        Function.update (fun k => T k (u k).1) i (T i y.1) j := fun j =>
      Function.apply_update (fun j (x : (N j).divisorialSubmodule ⊤) => T j x.1) u i y j
    simp only [h1]
    exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _
  have hT : ∀ (i : ι) (c : κ) (x : (rationalFunctionsPresheaf (Y i)).obj (op ⊤)),
      T i (scalarsToGlobalSections κ (f i) c • x) =
        (widePullback (Spec (.of κ)) Y f).germToFunctionField ⊤
          (scalarsToGlobalSections κ (WidePullback.base f) c) * T i x := by
    intro i c x
    change functionFieldMap (WidePullback.π f i) (toFF (Y i) (scalarsToGlobalSections κ (f i) c • x))
      = _
    rw [toFF_smul, map_mul, functionFieldMap_germ_scalar (f i) (WidePullback.π f i) c,
      WidePullback.π_arrow]
    rfl
  refine ⟨{ toFun := fun u => ⟨(toFF (widePullback (Spec (.of κ)) Y f)).symm
        (∏ j, T j (u j).1), hmem u⟩
            map_update_add' := fun u i a b => ?_
            map_update_smul' := fun u i c a => ?_ }, fun u => ?_⟩
  · apply Subtype.ext
    apply (toFF (widePullback (Spec (.of κ)) Y f)).injective
    simp only [RingEquiv.apply_symm_apply, Submodule.coe_add, Submodule.coe_mk, map_add]
    rw [hupd, hupd, hupd, Submodule.coe_add, map_add]
    ring
  · apply Subtype.ext
    apply (toFF (widePullback (Spec (.of κ)) Y f)).injective
    change toFF _ ((toFF _).symm _) = toFF _ ((scalarsToGlobalSections κ (WidePullback.base f) c) •
      (toFF _).symm _)
    rw [toFF_smul]
    simp only [RingEquiv.apply_symm_apply]
    rw [hupd, hupd]
    change T i (scalarsToGlobalSections κ (f i) c • a.1) * _ = _
    rw [hT]
    ring
  · exact RingEquiv.apply_symm_apply _ _

end MMP.Mori.Divisor
