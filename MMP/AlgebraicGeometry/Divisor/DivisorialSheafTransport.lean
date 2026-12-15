module
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure

/-!
# Divisorial sheaves under an isomorphism

Let `f : Y' ⟶ Y` be an isomorphism of locally Noetherian normal schemes. The map `E ↦ f⁻¹(E)` is a
bijection between the prime divisors of `Y` and of `Y'`, sending the generic point `η_E` to the
point `η_{E'}` with `f(η_{E'}) = η_E`, and the stalk map of `f` is an isomorphism of discrete
valuation rings `𝒪_{Y,E} ≅ 𝒪_{Y',E'}`. Pulling back rational functions, `u ↦ u ∘ f`, preserves
orders of vanishing: `v_{f⁻¹(E)}(u ∘ f) = v_E(u)`. If the divisors `D` on `Y` and `D'` on `Y'`
correspond under `f` (`d'_{f⁻¹(E)} = d_E`, that is `f^* D = D'`), then `u ↦ u ∘ f` maps
`𝒪_Y(D)(W)` bijectively onto `𝒪_{Y'}(D')(f⁻¹(W))` for every open `W ⊆ Y`. In particular an
automorphism `φ` of `Y` with `φ^* D = D` acts on the sections of `𝒪_Y(D)`.

## Main results

* `Mori.Divisor.valuation_stalkMap_eq_and_exists_divisorialSubmodule_equiv`: orders of vanishing
  and sections of divisorial sheaves are transported along an isomorphism.

## Implementation notes

* The prime divisor `f⁻¹(E)` is described by its generic point: `E'` corresponds to `E` when
  `f(η_{E'}) = η_E`. The invariance `f^* D = D'` reads `d'_{E'} = d_E` whenever `f(η_{E'}) = η_E`.
* A rational function on `Y` is a family of germs at the generic points of the irreducible
  components (`Mori.rationalFunctionsPresheaf`), and `u ∘ f` is described component by component:
  at the component `Z'` of `Y'` it is the image of the germ of `u` at the component `Z` of `Y` with
  `f(η_{Z'}) = η_Z`, under the stalk map of `f`. The order `v_E` is `Mori.PrimeDivisor.valuation`
  on the factor of `K(Y)` at the component of `E`.
* [Ambro2004] states the transport of sections of `𝒪_Y(D)` for an automorphism of a normal
  integral Noetherian scheme and a divisor with rational coefficients;
  `valuation_stalkMap_eq_and_exists_divisorialSubmodule_equiv` allows any isomorphism `f` of
  locally Noetherian normal schemes, with integral coefficients. For a `ℚ`-divisor `D` one has
  `𝒪_Y(D) = 𝒪_Y(⌊D⌋)`, and `φ^* D = D` implies `φ^* ⌊D⌋ = ⌊D⌋`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.Mori

namespace Divisor

section IsoTransport

variable {Y Y' : Scheme.{u}}

private theorem apply_inv_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (b : B) :
    g (inv g b) = b := by
  first
  | exact congrArg (fun h : B ⟶ B => h b) (IsIso.inv_hom_id g)
  | exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso g))).apply_symm_apply b

private theorem inv_apply_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (a : A) :
    inv g (g a) = a := by
  first
  | exact congrArg (fun h : A ⟶ A => h a) (IsIso.hom_inv_id g)
  | exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso g))).symm_apply_apply a

private theorem isoEq_of_apply_eq {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] {a b : A}
    (h : g a = g b) : a = b := by
  have h' := congrArg (fun x => inv g x) h
  simpa only [inv_apply_of_isIso] using h'

private theorem isoSpecializes_iff {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] {x y : A} :
    g x ⤳ g y ↔ x ⤳ y := by
  first
  | exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso g))).isInducing.specializes_iff
  | exact g.isOpenEmbedding.isInducing.specializes_iff

private noncomputable def isoOrderIso {A B : Scheme.{u}} (e : A ≅ B) : A ≃o B where
  toEquiv := ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).toEquiv)
  map_rel_iff' := by
    intro a b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isInducing.specializes_iff

private theorem coheight_apply_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (x : A) :
    Order.coheight (g x) = Order.coheight x := by
  rw [show g x = isoOrderIso (asIso g) x from rfl, Order.coheight_orderIso]

/-- The transport of a prime divisor along an isomorphism. -/
private noncomputable def isoPrimeDivisorMap {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (Q : PrimeDivisor A) : PrimeDivisor B :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne (g Q.genericPoint)
    (by rw [coheight_apply_of_isIso g, Q.coheight_genericPoint])

private theorem genericPoint_isoPrimeDivisorMap {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (Q : PrimeDivisor A) : (isoPrimeDivisorMap g Q).genericPoint = g Q.genericPoint :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

private theorem isoGenericPoint_mem_support {A : Scheme.{u}} (E : PrimeDivisor A) :
    E.genericPoint ∈ E.support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

private theorem isoEq_of_componentGenericPoint_eq {B : Scheme.{u}} {Z₁ Z₂ : irreducibleComponents B}
    (h : componentGenericPoint B Z₁ = componentGenericPoint B Z₂) : Z₁ = Z₂ :=
  Subtype.ext (((isGenericPoint_componentGenericPoint B Z₁).def.symm.trans
    (congrArg (fun p : B => closure ({p} : Set B)) h)).trans
    (isGenericPoint_componentGenericPoint B Z₂).def)

private theorem isoClosure_mem {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (Z : irreducibleComponents A) :
    closure {g (componentGenericPoint A Z)} ∈ irreducibleComponents B := by
  have hZ : closure {componentGenericPoint A Z} ∈ irreducibleComponents A := by
    rw [(isGenericPoint_componentGenericPoint A Z).def]
    exact Z.2
  rw [← AlgebraicGeometry.isMax_iff_closure_mem_irreducibleComponents] at hZ ⊢
  intro b hb
  have hb' : g (inv g b) ⤳ g (componentGenericPoint A Z) := by
    rw [apply_inv_of_isIso g]
    exact Scheme.le_iff_specializes.mp hb
  have h1 : inv g b ⤳ componentGenericPoint A Z := (isoSpecializes_iff g).mp hb'
  have h2 : componentGenericPoint A Z ⤳ inv g b :=
    Scheme.le_iff_specializes.mp (hZ (Scheme.le_iff_specializes.mpr h1))
  have h3 : g (componentGenericPoint A Z) ⤳ g (inv g b) := h2.map g.continuous
  rw [apply_inv_of_isIso g] at h3
  exact Scheme.le_iff_specializes.mpr h3

/-- The irreducible component of `B` whose generic point is the image of the generic point of `Z`
under an isomorphism `g`. -/
private noncomputable def isoCompMap {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (Z : irreducibleComponents A) : irreducibleComponents B :=
  ⟨closure {g (componentGenericPoint A Z)}, isoClosure_mem g Z⟩

private theorem componentGenericPoint_isoCompMap {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (Z : irreducibleComponents A) :
    componentGenericPoint B (isoCompMap g Z) = g (componentGenericPoint A Z) := by
  have h : IsGenericPoint (g (componentGenericPoint A Z)) (isoCompMap g Z).1 :=
    isGenericPoint_closure
  exact (isGenericPoint_componentGenericPoint B (isoCompMap g Z)).eq h

private theorem isoMem_compMap {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (W : B.Opens)
    {Z : irreducibleComponents A} (h : componentGenericPoint A Z ∈ g ⁻¹ᵁ W) :
    componentGenericPoint B (isoCompMap g Z) ∈ W := by
  rw [componentGenericPoint_isoCompMap]
  exact h

private theorem isoCompMap_component [IsNormal Y] (f : Y' ⟶ Y) [IsIso f] (E : PrimeDivisor Y)
    (E' : PrimeDivisor Y') (hgp : f E'.genericPoint = E.genericPoint) :
    isoCompMap f E'.component = E.component := by
  have h1 : f E'.genericPoint ∈ closure {f (componentGenericPoint Y' E'.component)} :=
    specializes_iff_mem_closure.mp (E'.specializes_genericPoint.map f.continuous)
  refine E.eq_component ?_
  intro x hx
  have hx' : x ∈ closure {E.genericPoint} := by
    have hx2 := hx
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hx2
    exact hx2
  rw [← hgp] at hx'
  exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure hx'

private theorem isoExists_preimage (f : Y' ⟶ Y) [IsIso f] (W : Y.Opens)
    (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W) :
    ∃ (Z' : irreducibleComponents Y') (_ : f (componentGenericPoint Y' Z') =
      componentGenericPoint Y Z), componentGenericPoint Y' Z' ∈ f ⁻¹ᵁ W := by
  refine ⟨isoCompMap (inv f) Z, ?_, ?_⟩
  · rw [componentGenericPoint_isoCompMap]
    exact apply_inv_of_isIso f _
  · show f (componentGenericPoint Y' (isoCompMap (inv f) Z)) ∈ W
    rw [componentGenericPoint_isoCompMap, apply_inv_of_isIso]
    exact hZ

/-- The stalk map `𝒪_{Y,y} → 𝒪_{Y',x'}` of `f` at `x'`, for `f x' = y`. -/
private noncomputable def isoStalkPull (f : Y' ⟶ Y) {x' : Y'} {y : Y} (e : f x' = y) :
    Y.presheaf.stalk y →+* Y'.presheaf.stalk x' :=
  (f.stalkMap x').hom.comp (Y.presheaf.stalkSpecializes (specializes_of_eq e)).hom

private theorem isoBijective_stalkSpecializes {Z : Scheme.{u}} {x y : Z} (h : x ⤳ y)
    (hxy : y = x) : Function.Bijective (Z.presheaf.stalkSpecializes h).hom := by
  subst hxy
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Function.bijective_id

private theorem isoStalkPull_bijective (f : Y' ⟶ Y) [IsIso f] {x' : Y'} {y : Y}
    (e : f x' = y) : Function.Bijective (isoStalkPull f e) := by
  haveI : IsIso (f.stalkMap x') := by
    first
    | infer_instance
    | exact IsOpenImmersion.instIsIsoCommRingCatStalkMap f x'
  have h1 : Function.Bijective (f.stalkMap x').hom :=
    ConcreteCategory.bijective_of_isIso (f.stalkMap x')
  have h2 : Function.Bijective (Y.presheaf.stalkSpecializes (specializes_of_eq e)).hom :=
    isoBijective_stalkSpecializes (specializes_of_eq e) e.symm
  exact h1.comp h2

/-- A chosen inverse of `isoStalkPull`. -/
private noncomputable def isoStalkPullInv (f : Y' ⟶ Y) [IsIso f] {x' : Y'} {y : Y}
    (e : f x' = y) : Y'.presheaf.stalk x' → Y.presheaf.stalk y :=
  Function.surjInv (isoStalkPull_bijective f e).2

private theorem isoStalkPull_stalkPullInv (f : Y' ⟶ Y) [IsIso f] {x' : Y'} {y : Y}
    (e : f x' = y) (w : Y'.presheaf.stalk x') :
    isoStalkPull f e (isoStalkPullInv f e w) = w :=
  Function.surjInv_eq (isoStalkPull_bijective f e).2 w

private theorem isoStalkPull_stalkPullInv_cancel (f : Y' ⟶ Y) [IsIso f]
    (U : Y'.Opens) (v : ToType ((rationalFunctionsPresheaf Y').obj (op U)))
    {Z₁ Z₂ : {Z' : irreducibleComponents Y' // componentGenericPoint Y' Z' ∈ U}}
    {Z : irreducibleComponents Y}
    (e₁ : f (componentGenericPoint Y' Z₁.1) = componentGenericPoint Y Z)
    (e₂ : f (componentGenericPoint Y' Z₂.1) = componentGenericPoint Y Z) (h : Z₂ = Z₁) :
    isoStalkPull f e₁ (isoStalkPullInv f e₂ (v Z₂)) = v Z₁ := by
  subst h
  exact isoStalkPull_stalkPullInv f e₂ _

/-- The naturality of the stalk maps of `f` with respect to the passage from the local ring of a
prime divisor to the factor of the rational functions on its component. -/
private theorem isoStalkPull_toComponent (f : Y' ⟶ Y) [IsIso f] (E : PrimeDivisor Y)
    (E' : PrimeDivisor Y') (hgp : f E'.genericPoint = E.genericPoint)
    (e : f (componentGenericPoint Y' E'.component) = componentGenericPoint Y E.component)
    (a : E.localRing) :
    isoStalkPull f e (E.toComponent.hom a) = E'.toComponent.hom (isoStalkPull f hgp a) := by
  have hmap : f (componentGenericPoint Y' E'.component) ⤳ f E'.genericPoint :=
    E'.specializes_genericPoint.map f.continuous
  have e1 := Scheme.Hom.stalkSpecializes_stalkMap f (componentGenericPoint Y' E'.component)
    E'.genericPoint E'.specializes_genericPoint
  have e2 := Y.presheaf.stalkSpecializes_comp hmap (specializes_of_eq hgp)
  have e3 := Y.presheaf.stalkSpecializes_comp (specializes_of_eq e) E.specializes_genericPoint
  have h1 := congrArg
    (fun F => F.hom ((Y.presheaf.stalkSpecializes (specializes_of_eq hgp)).hom a)) e1
  have h2 := congrArg (fun F => F.hom a) e2
  have h3 := congrArg (fun F => F.hom a) e3
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2 h3
  show (f.stalkMap (componentGenericPoint Y' E'.component)).hom
      ((Y.presheaf.stalkSpecializes (specializes_of_eq e)).hom
        ((Y.presheaf.stalkSpecializes E.specializes_genericPoint).hom a)) =
    (Y'.presheaf.stalkSpecializes E'.specializes_genericPoint).hom
      ((f.stalkMap E'.genericPoint).hom
        ((Y.presheaf.stalkSpecializes (specializes_of_eq hgp)).hom a))
  rw [← h1, h2, ← h3]

variable [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y']

/-- The valuation `v_P` is carried to `v_F` by a map of the factors of `𝒦` compatible with an
isomorphism `𝒪_{Y,P} ≅ 𝒪_{Y',F}`: `v_F(T x) = v_P(x)`. -/
private theorem valuation_map_of_ringEquiv (P : PrimeDivisor Y) (F : PrimeDivisor Y')
    (φ : P.localRing ≃+* F.localRing)
    (T : Y.presheaf.stalk (componentGenericPoint Y P.component) →+*
      Y'.presheaf.stalk (componentGenericPoint Y' F.component))
    (hT : ∀ a, T (P.toComponent.hom a) = F.toComponent.hom (φ a))
    (x : Y.presheaf.stalk (componentGenericPoint Y P.component)) :
    F.valuation (T x) = P.valuation x := by
  let := P.toComponent.hom.toAlgebra
  have := isFractionRing_stalkToRationalFunctions P.genericPoint_mem_component
  have : Ring.KrullDimLE 1 P.localRing := krullDimLE_of_coheight_le P.coheight_genericPoint.le
  have := P.isDiscreteValuationRing_localRing
  let := F.toComponent.hom.toAlgebra
  have := isFractionRing_stalkToRationalFunctions F.genericPoint_mem_component
  have : Ring.KrullDimLE 1 F.localRing := krullDimLE_of_coheight_le F.coheight_genericPoint.le
  have := F.isDiscreteValuationRing_localRing
  let eP := IsLocalization.algEquiv (nonZeroDivisors P.localRing)
    (Y.presheaf.stalk (componentGenericPoint Y P.component)) (FractionRing P.localRing)
  let eF := IsLocalization.algEquiv (nonZeroDivisors F.localRing)
    (Y'.presheaf.stalk (componentGenericPoint Y' F.component)) (FractionRing F.localRing)
  change Ring.ordFrac F.localRing (eF (T x)) = Ring.ordFrac P.localRing (eP x)
  have key := MMP.Positivity.ordFrac_map_of_ringEquiv (K := FractionRing P.localRing)
    (K' := FractionRing F.localRing) φ
    ((eF.toRingEquiv.toRingHom.comp T).comp eP.symm.toRingEquiv.toRingHom) (fun r => by
      have h1 : eP.symm (algebraMap _ (FractionRing P.localRing) r) = P.toComponent.hom r :=
        eP.symm.commutes r
      have h2 : eF (F.toComponent.hom (φ r)) = algebraMap _ (FractionRing F.localRing) (φ r) :=
        eF.commutes (φ r)
      simp only [RingHom.coe_comp, Function.comp_apply]
      change eF (T (eP.symm (algebraMap _ (FractionRing P.localRing) r))) = _
      rw [h1, hT, h2]) (eP x)
  simpa using key

/-- Part (1): `v_{E'}(u ∘ f) = v_E(u)` for corresponding prime divisors. -/
private theorem isoValuation_stalkPull (f : Y' ⟶ Y) [IsIso f] (E : PrimeDivisor Y)
    (E' : PrimeDivisor Y') (hgp : f E'.genericPoint = E.genericPoint)
    (e : f (componentGenericPoint Y' E'.component) = componentGenericPoint Y E.component)
    (x : Y.presheaf.stalk (componentGenericPoint Y E.component)) :
    E'.valuation (isoStalkPull f e x) = E.valuation x :=
  valuation_map_of_ringEquiv E E' (RingEquiv.ofBijective (isoStalkPull f hgp) (isoStalkPull_bijective f hgp))
    (isoStalkPull f e) (fun a => isoStalkPull_toComponent f E E' hgp e a) x

private theorem isoOrdGE_stalkPull_iff (f : Y' ⟶ Y) [IsIso f] (E : PrimeDivisor Y)
    (E' : PrimeDivisor Y') (hgp : f E'.genericPoint = E.genericPoint)
    (e : f (componentGenericPoint Y' E'.component) = componentGenericPoint Y E.component)
    (x : Y.presheaf.stalk (componentGenericPoint Y E.component)) (n : ℤ) :
    E'.OrdGE n (isoStalkPull f e x) ↔ E.OrdGE n x := by
  unfold PrimeDivisor.OrdGE
  rw [isoValuation_stalkPull f E E' hgp e x,
    map_eq_zero_iff (isoStalkPull f e) (isoStalkPull_bijective f e).1]

/-- The pull-back `u ↦ u ∘ f` of a section of `𝒦_Y` over `W` to a section of `𝒦_{Y'}` over
`f⁻¹(W)`, component by component. -/
private noncomputable def isoPullSec (f : Y' ⟶ Y) [IsIso f] (W : Y.Opens)
    (u : ToType ((rationalFunctionsPresheaf Y).obj (op W))) :
    ToType ((rationalFunctionsPresheaf Y').obj (op (f ⁻¹ᵁ W))) :=
  fun Z' => isoStalkPull f (componentGenericPoint_isoCompMap f Z'.1).symm
    (u ⟨isoCompMap f Z'.1, isoMem_compMap f W Z'.2⟩)

private theorem isoPullSec_apply_of_eq (f : Y' ⟶ Y) [IsIso f] (W : Y.Opens)
    (u : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (Z' : irreducibleComponents Y') (Z : irreducibleComponents Y)
    (hZ' : componentGenericPoint Y' Z' ∈ f ⁻¹ᵁ W) (hZ : componentGenericPoint Y Z ∈ W)
    (e : f (componentGenericPoint Y' Z') = componentGenericPoint Y Z) :
    isoPullSec f W u ⟨Z', hZ'⟩ = isoStalkPull f e (u ⟨Z, hZ⟩) := by
  have h : isoCompMap f Z' = Z :=
    isoEq_of_componentGenericPoint_eq ((componentGenericPoint_isoCompMap f Z').trans e)
  subst h
  rfl

private theorem isoPullSec_injective (f : Y' ⟶ Y) [IsIso f] (W : Y.Opens)
    {u u' : ToType ((rationalFunctionsPresheaf Y).obj (op W))}
    (h : isoPullSec f W u = isoPullSec f W u') : u = u' := by
  funext ⟨Z, hZ⟩
  obtain ⟨Z', e, hZ'⟩ := isoExists_preimage f W Z hZ
  have h1 := congrFun h ⟨Z', hZ'⟩
  rw [isoPullSec_apply_of_eq f W u Z' Z hZ' hZ e,
    isoPullSec_apply_of_eq f W u' Z' Z hZ' hZ e] at h1
  exact (isoStalkPull_bijective f e).1 h1

private theorem isoPullSec_surjective (f : Y' ⟶ Y) [IsIso f] (W : Y.Opens)
    (v : ToType ((rationalFunctionsPresheaf Y').obj (op (f ⁻¹ᵁ W)))) :
    ∃ u : ToType ((rationalFunctionsPresheaf Y).obj (op W)), isoPullSec f W u = v := by
  choose Zp he hZp using fun Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W} =>
    isoExists_preimage f W Z.1 Z.2
  obtain ⟨u, hu⟩ : ∃ u : ToType ((rationalFunctionsPresheaf Y).obj (op W)),
      ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W},
        u Z = isoStalkPullInv f (he Z) (v ⟨Zp Z, hZp Z⟩) :=
    ⟨fun Z => isoStalkPullInv f (he Z) (v ⟨Zp Z, hZp Z⟩), fun _ => rfl⟩
  refine ⟨u, ?_⟩
  funext ⟨Z', hZ'⟩
  have hZ0 := isoMem_compMap f W hZ'
  have e₁ : f (componentGenericPoint Y' Z') = componentGenericPoint Y (isoCompMap f Z') :=
    (componentGenericPoint_isoCompMap f Z').symm
  have e₂ : f (componentGenericPoint Y' (Zp ⟨isoCompMap f Z', hZ0⟩)) =
      componentGenericPoint Y (isoCompMap f Z') := he ⟨isoCompMap f Z', hZ0⟩
  have h : (⟨Zp ⟨isoCompMap f Z', hZ0⟩, hZp ⟨isoCompMap f Z', hZ0⟩⟩ :
      {Z' : irreducibleComponents Y' // componentGenericPoint Y' Z' ∈ f ⁻¹ᵁ W}) =
      ⟨Z', hZ'⟩ :=
    Subtype.ext (isoEq_of_componentGenericPoint_eq (isoEq_of_apply_eq f (e₂.trans e₁.symm)))
  rw [isoPullSec_apply_of_eq f W u Z' (isoCompMap f Z') hZ' hZ0 e₁, hu]
  exact isoStalkPull_stalkPullInv_cancel f (f ⁻¹ᵁ W) v
    (Z₁ := ⟨Z', hZ'⟩) (Z₂ := ⟨Zp ⟨isoCompMap f Z', hZ0⟩, hZp ⟨isoCompMap f Z', hZ0⟩⟩)
    (Z := isoCompMap f Z') e₁ e₂ h

private theorem isoOrdGE_pullSec_iff (f : Y' ⟶ Y) [IsIso f] (E : PrimeDivisor Y)
    (E' : PrimeDivisor Y') (hgp : f E'.genericPoint = E.genericPoint) (W : Y.Opens)
    (u : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (hE' : componentGenericPoint Y' E'.component ∈ f ⁻¹ᵁ W)
    (hE : componentGenericPoint Y E.component ∈ W) (n : ℤ) :
    E'.OrdGE n (isoPullSec f W u ⟨E'.component, hE'⟩) ↔ E.OrdGE n (u ⟨E.component, hE⟩) := by
  have hcomp := isoCompMap_component f E E' hgp
  have e : f (componentGenericPoint Y' E'.component) = componentGenericPoint Y E.component :=
    (componentGenericPoint_isoCompMap f E'.component).symm.trans
      (congrArg (componentGenericPoint Y) hcomp)
  rw [isoPullSec_apply_of_eq f W u E'.component E.component hE' hE e]
  exact isoOrdGE_stalkPull_iff f E E' hgp e _ n

/-- Sections of `𝒦_Y` over `W` lie in `𝒪_Y(D)` exactly when their pull-backs lie in
`𝒪_{Y'}(D')`. -/
private theorem isoIsDivisorialSection_pullSec_iff (f : Y' ⟶ Y) [IsIso f] (D : Divisor Y)
    (D' : Divisor Y')
    (hD : ∀ (E : PrimeDivisor Y) (E' : PrimeDivisor Y'), f E'.genericPoint = E.genericPoint →
      D'.coeff E' = D.coeff E) (W : Y.Opens)
    (u : ToType ((rationalFunctionsPresheaf Y).obj (op W))) :
    D.IsDivisorialSection W u ↔ D'.IsDivisorialSection (f ⁻¹ᵁ W) (isoPullSec f W u) := by
  constructor
  · intro h E' hE'
    obtain ⟨E, hgp⟩ : ∃ E : PrimeDivisor Y, f E'.genericPoint = E.genericPoint :=
      ⟨isoPrimeDivisorMap f E', (genericPoint_isoPrimeDivisorMap f E').symm⟩
    have hE'W : E'.genericPoint ∈ f ⁻¹ᵁ W := E'.genericPoint_mem_of_nonempty hE'
    have hEW : (E.support ∩ (W : Set Y)).Nonempty := by
      refine ⟨E.genericPoint, isoGenericPoint_mem_support E, ?_⟩
      have h2 : f E'.genericPoint ∈ W := hE'W
      rwa [hgp] at h2
    rw [hD E E' hgp]
    exact (isoOrdGE_pullSec_iff f E E' hgp W u _ _ _).mpr (h E hEW)
  · intro h E hEW
    obtain ⟨E', hgp⟩ : ∃ E' : PrimeDivisor Y', f E'.genericPoint = E.genericPoint :=
      ⟨isoPrimeDivisorMap (inv f) E, by
        rw [genericPoint_isoPrimeDivisorMap]
        exact apply_inv_of_isIso f _⟩
    have hEW' : E.genericPoint ∈ W := E.genericPoint_mem_of_nonempty hEW
    have hE'W : (E'.support ∩ ((f ⁻¹ᵁ W : Y'.Opens) : Set Y')).Nonempty := by
      refine ⟨E'.genericPoint, isoGenericPoint_mem_support E', ?_⟩
      show f E'.genericPoint ∈ W
      rwa [hgp]
    have h' := h E' hE'W
    rw [hD E E' hgp] at h'
    exact (isoOrdGE_pullSec_iff f E E' hgp W u _ _ _).mp h'

/-- The map `u ↦ u ∘ f` on sections of the divisorial sheaves. -/
private noncomputable def isoPullSub (f : Y' ⟶ Y) [IsIso f] (D : Divisor Y) (D' : Divisor Y')
    (hD : ∀ (E : PrimeDivisor Y) (E' : PrimeDivisor Y'), f E'.genericPoint = E.genericPoint →
      D'.coeff E' = D.coeff E) (W : Y.Opens) (u : D.divisorialSubmodule W) :
    D'.divisorialSubmodule (f ⁻¹ᵁ W) :=
  ⟨isoPullSec f W u.1, (isoIsDivisorialSection_pullSec_iff f D D' hD W u.1).mp u.2⟩

private theorem isoPullSub_bijective (f : Y' ⟶ Y) [IsIso f] (D : Divisor Y) (D' : Divisor Y')
    (hD : ∀ (E : PrimeDivisor Y) (E' : PrimeDivisor Y'), f E'.genericPoint = E.genericPoint →
      D'.coeff E' = D.coeff E) (W : Y.Opens) :
    Function.Bijective (isoPullSub f D D' hD W) := by
  refine ⟨fun u u' h => ?_, fun v => ?_⟩
  · exact Subtype.ext (isoPullSec_injective f W (u := u.1) (u' := u'.1) (congrArg Subtype.val h))
  · obtain ⟨u, hu⟩ := isoPullSec_surjective f W v.1
    refine ⟨⟨u, (isoIsDivisorialSection_pullSec_iff f D D' hD W u).mpr ?_⟩, Subtype.ext hu⟩
    rw [hu]
    exact v.2

end IsoTransport

/-- **Divisorial sheaves under an isomorphism.** Let `f : Y' ⟶ Y` be an isomorphism of locally
Noetherian normal schemes, and let `D` on `Y` and `D'` on `Y'` be divisors with `d'_{E'} = d_E`
whenever `f(η_{E'}) = η_E` (that is, `f^* D = D'`). Then
1. for prime divisors `E'` and `E` with `f(η_{E'}) = η_E`, pulling back along `f` preserves the
   order of vanishing: `v_{E'}(u ∘ f) = v_E(u)`;
2. for every open `W ⊆ Y`, `u ↦ u ∘ f` is a bijection `𝒪_Y(D)(W) ≃ 𝒪_{Y'}(D')(f⁻¹(W))`. -/
@[mmp "lem_msp_power_generation_eigenprojector_divisorial_transport"]
public theorem valuation_stalkMap_eq_and_exists_divisorialSubmodule_equiv
    {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y']
    [IsNormal Y'] (f : Y' ⟶ Y) [IsIso f] (D : Divisor Y) (D' : Divisor Y')
    (hD : ∀ (E : PrimeDivisor Y) (E' : PrimeDivisor Y'), f E'.genericPoint = E.genericPoint →
      D'.coeff E' = D.coeff E) :
    -- (1) `v_{f⁻¹(E)}(u ∘ f) = v_E(u)`
    (∀ (E : PrimeDivisor Y) (E' : PrimeDivisor Y'), f E'.genericPoint = E.genericPoint →
      ∀ (e : f (componentGenericPoint Y' E'.component) = componentGenericPoint Y E.component)
        (u : Y.presheaf.stalk (componentGenericPoint Y E.component)),
        E'.valuation ((f.stalkMap (componentGenericPoint Y' E'.component)).hom
          ((Y.presheaf.stalkSpecializes (specializes_of_eq e)).hom u)) = E.valuation u) ∧
    -- (2) `u ↦ u ∘ f` maps `𝒪_Y(D)(W)` bijectively onto `𝒪_{Y'}(D')(f⁻¹(W))`
    (∀ W : Y.Opens, ∃ τ : D.divisorialSubmodule W ≃ D'.divisorialSubmodule (f ⁻¹ᵁ W),
      ∀ (u : D.divisorialSubmodule W) (Z' : irreducibleComponents Y')
        (Z : irreducibleComponents Y) (hZ' : componentGenericPoint Y' Z' ∈ f ⁻¹ᵁ W)
        (hZ : componentGenericPoint Y Z ∈ W)
        (e : f (componentGenericPoint Y' Z') = componentGenericPoint Y Z),
        (τ u).1 ⟨Z', hZ'⟩ = (f.stalkMap (componentGenericPoint Y' Z')).hom
          ((Y.presheaf.stalkSpecializes (specializes_of_eq e)).hom (u.1 ⟨Z, hZ⟩))) :=
  ⟨fun E E' hgp e u => isoValuation_stalkPull f E E' hgp e u, fun W =>
    ⟨Equiv.ofBijective _ (isoPullSub_bijective f D D' hD W),
      fun u Z' Z hZ' hZ e => isoPullSec_apply_of_eq f W u.1 Z' Z hZ' hZ e⟩⟩

end Divisor

end MMP.Mori

end
