module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTransport
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalInvariance
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs

/-!
# Automorphisms of fibre powers and invariance of pulled-back divisors

Let `k` be a field, `X` and `T` integral `k`-schemes, and `V` an integral normal scheme. Let
`h : V → T` be a dominant morphism locally of finite presentation, `p : V → X` a dominant
morphism, and `e_1, …, e_s` automorphisms of `V` over `T` (`e_i ≫ h = h`). Let `V^sm` be the
smooth locus of `h` and `V^{(s)} = V ×_T ⋯ ×_T V` the fibre power, with projections `p_i`,
structure morphism `h^{(s)}`, open subset `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` and induced automorphism
`ĝ^{(s)} = e_1 ×_T ⋯ ×_T e_s`. For a `ℚ`-divisor `E` on `V`, let `E^{[i]}` be the closure in
`V^{(s)}` of the pull-back of `E|_{V^sm}` along the restriction `V^{(s)}_∘ → V^sm` of `p_i`. Fix
a rational form `Ω` on `X` and a rational form `ω_T` on `T` whose divisor is Cartier, let
`K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` be the relative canonical divisor of `V` over `T`, and
let `K^{(s)} = ∑ᵢ (K_{V/T})^{[i]}` be the relative canonical divisor of `V^{(s)}`.

Then `h^{(s)} ∘ ĝ^{(s)} = h^{(s)}`, `p_i ∘ ĝ^{(s)} = e_i ∘ p_i`, `ĝ^{(s)}` is multiplicative in
`(e_1, …, e_s)`, `ĝ^{(s)}` preserves `V^{(s)}_∘`, `E^{[i]}` is `ĝ^{(s)}`-invariant when `E` is
`e_i`-invariant, and `K^{(s)}` is `ĝ^{(s)}`-invariant when moreover every `e_i` lies over `X`
(`e_i ≫ p = p`).

## Main results

* `Flips.coeff_fibrePowerRelativeCanonicalDivisor_eq_of_widePullbackAut`: the compatibility of
  `ĝ^{(s)}` with `h^{(s)}`, the projections and composition, the invariance of `V^{(s)}_∘`, of
  `E^{[i]}` and of `K^{(s)}`.

## Implementation notes

* The fibre power is `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, with
  `p_i = Limits.WidePullback.π _ i`, `h^{(s)} = Limits.WidePullback.base` and
  `ĝ^{(s)} = Flips.widePullbackAut`; it is an isomorphism by construction. `E^{[i]}` is
  `Flips.fibrePowerPullback h i E` and `K^{(s)}` is `Flips.fibrePowerRelativeCanonicalDivisor`.
* For an automorphism `φ` of a scheme `Y`, a divisor `D = ∑ d_P P` on `Y` satisfies `φ^* D = D`
  when `d_{φ⁻¹(P)} = d_P` for every prime divisor `P` with generic point `η_P`. The prime divisor
  `φ⁻¹(P)` is the one whose generic point is `φ⁻¹(η_P)`, so the condition is stated as:
  `d_{P'} = d_P` whenever `φ(η_{P'}) = η_P`.
* The `e_i` form an arbitrary family `e : Fin s → (V ≅ V)` over `T`. Multiplicativity is stated
  for families `e`, `e'`, `e''` with `e_i ∘ e'_i = e''_i` for all `i`.
* The compatibility `e_i ≫ p = p` is only used for `K^{(s)}`, through the pull-back `p^* Ω` in
  `K_{V/T}`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Aux

/-- The order isomorphism of the underlying posets of an isomorphism of schemes. -/
private noncomputable def isoOrderIso' {A B : Scheme.{u}} (e : A ≅ B) : A ≃o B where
  toEquiv := ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).toEquiv)
  map_rel_iff' := by
    intro a b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isInducing.specializes_iff

private theorem coheight_apply_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (x : A) :
    Order.coheight (g x) = Order.coheight x := by
  rw [show g x = isoOrderIso' (asIso g) x from rfl, Order.coheight_orderIso]

/-- Every prime divisor of the source of an isomorphism is carried to a prime divisor. -/
private theorem exists_primeDivisor_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (H : MMP.Mori.PrimeDivisor A) :
    ∃ G : MMP.Mori.PrimeDivisor B, g H.genericPoint = G.genericPoint :=
  ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (g H.genericPoint)
    (by rw [coheight_apply_of_isIso g, H.coheight_genericPoint]),
   (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _).symm⟩

/-- A point of coheight `0` lies outside the support of every divisor. -/
private theorem notMem_supp_of_coheight_eq_zero {X : Scheme.{u}} {R : Type*} [Zero R]
    (D : DivisorWithCoeffs R X) {x : X} (hx : Order.coheight x = 0) : x ∉ D.supp := by
  intro h
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have h1 : E.genericPoint ⤳ x := specializes_iff_mem_closure.mpr hE
  have h2 : x ⤳ E.genericPoint := (Order.coheight_eq_zero.mp hx) (b := E.genericPoint) h1
  have heq : E.genericPoint = x := (h1.antisymm h2).eq
  have := E.coheight_genericPoint
  rw [heq, hx] at this
  exact zero_ne_one this

private theorem coheight_componentGenericPoint {X : Scheme.{u}} (Z : irreducibleComponents X) :
    Order.coheight (componentGenericPoint X Z) = 0 := by
  have hZ := isGenericPoint_componentGenericPoint X Z
  rw [Order.coheight_eq_zero]
  intro b hb
  have hb' : b ⤳ componentGenericPoint X Z := hb
  have h1 : Z.1 ⊆ closure {b} := by
    rw [← hZ.def]
    exact hb'.closure_subset
  have h2 : closure {b} ⊆ Z.1 := Z.2.2 isIrreducible_singleton.closure h1
  have h3 : b ∈ closure {componentGenericPoint X Z} := by
    rw [hZ.def]
    exact h2 (subset_closure rfl)
  exact specializes_iff_mem_closure.mpr h3

/-- The coefficient of the pull-back of a Cartier divisor `D` along a morphism `g` inducing an
isomorphism of stalks at the generic point `η_H` of a prime divisor `H`, with `g(η_H) = η_G`, is
the coefficient of `D` along `G`. -/
private theorem coeff_eq_of_isPullback_of_stalkMap_isIso {Y Y' : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y)
    {D : Divisor Y} (hDc : D.IsCartier)
    {hD : ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ D.supp}
    {D' : Divisor Y'} (hpb : D.IsPullback g hD D')
    (H : MMP.Mori.PrimeDivisor Y') (G : MMP.Mori.PrimeDivisor Y)
    (heq : g H.genericPoint = G.genericPoint) [IsIso (g.stalkMap H.genericPoint)] :
    D'.coeff H = D.coeff G := by
  obtain ⟨U, hU, φ, hφ⟩ := hDc G.genericPoint
  have hE : (H.support ∩ g ⁻¹ᵁ U).Nonempty :=
    ⟨H.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support H,
      show g H.genericPoint ∈ U from heq ▸ hU⟩
  rw [hpb U φ hφ H hE,
    hφ G ⟨G.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support G, hU⟩]
  have hZ := H.map_componentGenericPoint_mem g hE
  have hW : g (componentGenericPoint Y' H.component) ∈ G.component.1 := by
    have hsp : g (componentGenericPoint Y' H.component) ⤳ G.genericPoint :=
      heq ▸ (H.specializes_genericPoint.map g.continuous)
    have h2 : G.genericPoint ∈ (pointComponent (g (componentGenericPoint Y' H.component))).1 :=
      hsp.mem_closed (isClosed_of_mem_irreducibleComponents _ (pointComponent _).2)
        (mem_pointComponent _)
    rw [← eq_of_mem_irreducibleComponents h2 G.genericPoint_mem_component]
    exact mem_pointComponent _
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hD H.component) hW
  rw [pullbackComponent_eq hD hφ hZ hW a ha]
  exact MMP.Positivity.ordUnit_stalkMap_eq_ord H G heq φ hW a ha

open Classical in
/-- The pull-back of a Cartier divisor is Cartier. -/
private theorem isCartier_of_isPullback {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) {D : Divisor Y} (hDc : D.IsCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp}
    {F : Divisor X} (hpb : D.IsPullback f hB F) : F.IsCartier := by
  intro x
  obtain ⟨U, hU, φ, hφ⟩ := hDc (f x)
  let ψ : (RationalFunctions X)ˣ := (RationalFunctions.unitsEquiv X).symm fun Z =>
    if hZ : f (componentGenericPoint X Z) ∈ U then pullbackComponent f hB hφ Z hZ else 1
  refine ⟨f ⁻¹ᵁ U, hU, ψ, fun E hE => ?_⟩
  rw [hpb U φ hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  have : Units.map (RationalFunctions.component X E.component).toMonoidHom ψ =
      pullbackComponent f hB hφ E.component (E.map_componentGenericPoint_mem f hE) := by
    ext
    change (if hZ : f (componentGenericPoint X E.component) ∈ U then
      pullbackComponent f hB hφ E.component hZ else 1).val = _
    rw [dite_eq_left (E.map_componentGenericPoint_mem f hE)]
  rw [this]

/-- The pull-back predicate along equal morphisms. -/
private theorem isPullback_congr_hom {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) {D : Divisor Y}
    {hB₁ : ∀ Z : irreducibleComponents X, f₁ (componentGenericPoint X Z) ∉ D.supp}
    {hB₂ : ∀ Z : irreducibleComponents X, f₂ (componentGenericPoint X Z) ∉ D.supp}
    {F : Divisor X} (hp : D.IsPullback f₁ hB₁ F) : D.IsPullback f₂ hB₂ F := by
  subst hf
  exact hp

/-- On a normal scheme a generization of a point lies on the irreducible component of the point. -/
private theorem pointComponent_eq_of_specializes {X : Scheme.{u}} [IsNormal X] {x y : X}
    (h : x ⤳ y) : pointComponent x = pointComponent y :=
  eq_of_mem_irreducibleComponents
    (h.mem_closed (isClosed_of_mem_irreducibleComponents _ (pointComponent x).2)
      (mem_pointComponent x)) (mem_pointComponent y)

/-- **Pull-back of Cartier divisors along a composite**: `g^*(f^*L) = e^*L` for `e = g ≫ f`,
for an arbitrary normal target. -/
private theorem isPullback_comp_aux {X Y Z : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [IsNormal Z] {f : Y ⟶ X} {g : Z ⟶ Y} {e : Z ⟶ X} (he : g ≫ f = e)
    {L : Divisor X} {L' : Divisor Y} {L'' : Divisor Z}
    {hB : ∀ W : irreducibleComponents Y, f (componentGenericPoint Y W) ∉ L.supp}
    {hB' : ∀ W : irreducibleComponents Z, g (componentGenericPoint Z W) ∉ L'.supp}
    (h : L.IsPullback f hB L') (h' : L'.IsPullback g hB' L'')
    (hB'' : ∀ W : irreducibleComponents Z, e (componentGenericPoint Z W) ∉ L.supp) :
    L.IsPullback e hB'' L'' := by
  subst he
  intro U φ hφ E hE
  have hψ := h.isLocalEquation hφ
  rw [h' (f ⁻¹ᵁ U) _ hψ E hE]
  congr 1
  set z := componentGenericPoint Z E.component
  have hzU : f (g z) ∈ U := E.map_componentGenericPoint_mem (g ≫ f) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hzU (hB'' _) (mem_pointComponent ((g ≫ f) z))
  rw [pullbackComponent_eq hB'' hφ hzU _ a ha]
  set W := pointComponent (g z)
  have hspec : componentGenericPoint Y W ⤳ g z :=
    (isGenericPoint_componentGenericPoint Y W).specializes (mem_pointComponent _)
  have hWU : f (componentGenericPoint Y W) ∈ U :=
    (f.base.hom.map_specializes hspec).mem_open U.isOpen hzU
  have hb : (stalkToRationalFunctions Y (mem_pointComponent (g z))).hom
      (Units.map (f.stalkMap (g z)).hom.toMonoidHom a) =
      ((pullbackLocalEquation f hB hφ : (RationalFunctions Y)ˣ) : RationalFunctions Y) W := by
    have e1 := congrArg Units.val (pullbackLocalEquation_apply f hB hφ W hWU)
    refine Eq.trans ?_ e1.symm
    have hW1 : f (componentGenericPoint Y W) ∈ (pointComponent ((g ≫ f) z)).1 := by
      have this : pointComponent (f (componentGenericPoint Y W)) = pointComponent (f (g z)) :=
        pointComponent_eq_of_specializes (f.base.hom.map_specializes hspec)
      show f (componentGenericPoint Y W) ∈ (pointComponent (f (g z))).1
      rw [← this]
      exact mem_pointComponent _
    rw [pullbackComponent_eq hB hφ hWU hW1
      (Units.map (X.presheaf.stalkSpecializes
        (f.base.hom.map_specializes hspec)).hom.toMonoidHom a) ?_]
    · change (stalkToRationalFunctions Y _).hom ((f.stalkMap (g z)).hom a.val) =
        (f.stalkMap _).hom ((X.presheaf.stalkSpecializes
          (f.base.hom.map_specializes hspec)).hom a.val)
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, stalkToRationalFunctions,
        Scheme.Hom.stalkSpecializes_stalkMap]
    · change (X.presheaf.stalkSpecializes (f.base.hom.map_specializes hspec) ≫
        X.presheaf.stalkSpecializes _).hom a.val = _
      rw [TopCat.Presheaf.stalkSpecializes_comp]
      exact ha
  rw [pullbackComponent_eq hB' hψ _ (mem_pointComponent (g z)) _ hb]
  ext
  change _ = ((g ≫ f).stalkMap z).hom a.val
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- The stalk maps of an isomorphism are isomorphisms. -/
private theorem isIso_stalkMap_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (x : A) :
    IsIso (g.stalkMap x) :=
  IsOpenImmersion.instIsIsoCommRingCatStalkMap g x

/-- A point of coheight `0` is the generic point of an irreducible component. -/
private theorem exists_component_of_coheight_eq_zero {X : Scheme.{u}} {x : X}
    (hx : Order.coheight x = 0) : ∃ Z : irreducibleComponents X, componentGenericPoint X Z = x := by
  have hmax : IsMax x := Order.coheight_eq_zero.mp hx
  have hZ : closure {x} ∈ irreducibleComponents X :=
    (AlgebraicGeometry.isMax_iff_closure_mem_irreducibleComponents x).mp hmax
  exact ⟨⟨closure {x}, hZ⟩,
    (isGenericPoint_componentGenericPoint X ⟨closure {x}, hZ⟩).eq isGenericPoint_closure⟩

/-- **Invariance of pull-backs.** Let `f : X ⟶ Y` and let `φ'`, `φ` be automorphisms of `X`, `Y`
with `φ' ≫ f = f ≫ φ`. If a Cartier divisor `D` on `Y` is `φ`-invariant, then its pull-back `F`
along `f` is `φ'`-invariant. -/
private theorem coeff_eq_of_isPullback_of_comm {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : X ⟶ Y) (φ' : X ⟶ X) [IsIso φ'] (φ : Y ⟶ Y) [IsIso φ] (hcomm : φ' ≫ f = f ≫ φ)
    {D : Divisor Y} (hDc : D.IsCartier)
    (hDinv : ∀ G G' : MMP.Mori.PrimeDivisor Y, φ G'.genericPoint = G.genericPoint →
      D.coeff G' = D.coeff G)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp}
    {F : Divisor X} (hpb : D.IsPullback f hB F)
    (H H' : MMP.Mori.PrimeDivisor X) (hH : φ' H'.genericPoint = H.genericPoint) :
    F.coeff H' = F.coeff H := by
  have hBφ : ∀ Z : irreducibleComponents Y, φ (componentGenericPoint Y Z) ∉ D.supp := fun Z =>
    notMem_supp_of_coheight_eq_zero D
      (by rw [coheight_apply_of_isIso φ, coheight_componentGenericPoint])
  obtain ⟨Dt, hDt⟩ := hDc.exists_isPullback (f := φ) hBφ
  have hDtD : Dt = D := by
    ext G'
    obtain ⟨G, hG⟩ := exists_primeDivisor_of_isIso φ G'
    haveI := isIso_stalkMap_of_isIso φ G'.genericPoint
    rw [coeff_eq_of_isPullback_of_stalkMap_isIso φ hDc hDt G' G hG]
    exact (hDinv G G' hG).symm
  rw [hDtD] at hDt
  have hFc := isCartier_of_isPullback f hDc hpb
  have hBφ' : ∀ Z : irreducibleComponents X, φ' (componentGenericPoint X Z) ∉ F.supp :=
    fun Z => notMem_supp_of_coheight_eq_zero F
      (by rw [coheight_apply_of_isIso φ', coheight_componentGenericPoint])
  obtain ⟨F'', hF''⟩ := hFc.exists_isPullback (f := φ') hBφ'
  have hB1 : ∀ Z : irreducibleComponents X, (φ' ≫ f) (componentGenericPoint X Z) ∉ D.supp := by
    intro Z
    obtain ⟨Z', hZ'⟩ := exists_component_of_coheight_eq_zero (X := X)
      (x := φ' (componentGenericPoint X Z))
      (by rw [coheight_apply_of_isIso φ', coheight_componentGenericPoint])
    have := hB Z'
    rw [hZ'] at this
    exact this
  have hB2 : ∀ Z : irreducibleComponents X, (f ≫ φ) (componentGenericPoint X Z) ∉ D.supp := by
    rw [← hcomm]
    exact hB1
  have h1 : D.IsPullback (φ' ≫ f) hB1 F'' :=
    isPullback_comp_aux rfl hpb hF'' hB1
  have h2 : D.IsPullback (f ≫ φ) hB2 F :=
    isPullback_comp_aux rfl hDt hpb hB2
  have h1' : D.IsPullback (f ≫ φ) hB2 F'' := isPullback_congr_hom hcomm h1
  have hFF : F'' = F := Divisor.IsPullback.eq hDc h1' h2
  rw [hFF] at hF''
  haveI := isIso_stalkMap_of_isIso φ' H'.genericPoint
  exact coeff_eq_of_isPullback_of_stalkMap_isIso φ' hFc hF'' H' H hH

/-- **Invariance of pull-backs of `ℚ`-divisors.** The `ℚ`-divisor version of
`coeff_eq_of_isPullback_of_comm`. -/
private theorem coeff_qpullback_eq_of_comm {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : X ⟶ Y) (φ' : X ⟶ X) [IsIso φ'] (φ : Y ⟶ Y) [IsIso φ] (hcomm : φ' ≫ f = f ≫ φ)
    {B : QDivisor Y} (hBq : B.IsQCartier)
    (hBinv : ∀ G G' : MMP.Mori.PrimeDivisor Y, φ G'.genericPoint = G.genericPoint →
      B.coeff G' = B.coeff G)
    (hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp)
    (H H' : MMP.Mori.PrimeDivisor X) (hH : φ' H'.genericPoint = H.genericPoint) :
    (B.pullback hBq hB).coeff H' = (B.pullback hBq hB).coeff H := by
  have hm₀ : 0 < B.cartierIndex hBq := QDivisor.cartierIndex_pos hBq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hBq
  obtain ⟨D', hD', hpb⟩ := QDivisor.isPullback_pullback hBq hB (B.cartierIndex hBq) hm₀ D₀ hD₀ hD₀c
  have hm₀q : ((B.cartierIndex hBq : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hcoeff : ∀ (D : Divisor Y) (B' : QDivisor Y), Divisor.toQDivisor D =
      ((B.cartierIndex hBq : ℕ) : ℤ) • B' → ∀ G, (D.coeff G : ℚ) =
        ((B.cartierIndex hBq : ℕ) : ℚ) * B'.coeff G := by
    intro D B' h G
    have := congrArg (fun T : QDivisor Y => T.coeff G) h
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  have hinv : ∀ G G' : MMP.Mori.PrimeDivisor Y, φ G'.genericPoint = G.genericPoint →
      D₀.coeff G' = D₀.coeff G := by
    intro G G' hG
    have h1 := hcoeff D₀ B hD₀ G'
    have h2 := hcoeff D₀ B hD₀ G
    rw [hBinv G G' hG] at h1
    exact_mod_cast h1.trans h2.symm
  have key := coeff_eq_of_isPullback_of_comm f φ' φ hcomm hD₀c hinv hpb H H' hH
  have h1 : (D'.coeff H' : ℚ) = ((B.cartierIndex hBq : ℕ) : ℚ) * (B.pullback hBq hB).coeff H' := by
    have := congrArg (fun T : QDivisor X => T.coeff H') hD'
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  have h2 : (D'.coeff H : ℚ) = ((B.cartierIndex hBq : ℕ) : ℚ) * (B.pullback hBq hB).coeff H := by
    have := congrArg (fun T : QDivisor X => T.coeff H) hD'
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  have h3 : (D'.coeff H' : ℚ) = D'.coeff H := by exact_mod_cast key
  rw [h1, h2] at h3
  exact mul_left_cancel₀ hm₀q h3

private theorem mem_iInf_fin {Z : Type*} [TopologicalSpace Z] {s : ℕ}
    (U : Fin s → TopologicalSpace.Opens Z) (x : Z) : x ∈ (⨅ j, U j) ↔ ∀ j, x ∈ U j := by
  have key : ∀ t : Finset (Fin s), x ∈ t.inf U ↔ ∀ j ∈ t, x ∈ U j := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.inf_insert]; simp [ih]
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

private theorem smoothLocus_congr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y}
    [LocallyOfFinitePresentation f₁] [LocallyOfFinitePresentation f₂] (hf : f₁ = f₂) :
    f₁.smoothLocus = f₂.smoothLocus := by
  subst hf
  rfl

/-- An automorphism of `V` over `T` preserves the smooth locus of `V ⟶ T`. -/
private theorem preimage_smoothLocus_eq_of_comp_eq {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] (φ : V ⟶ V) [IsIso φ] (hφ : φ ≫ h = h) :
    φ ⁻¹ᵁ h.smoothLocus = h.smoothLocus := by
  rw [Scheme.Hom.preimage_smoothLocus_eq φ h]
  exact smoothLocus_congr hφ

/-- An automorphism of an open subscheme-stable open `U` restricts to an automorphism of `U`. -/
private theorem exists_restrict_isIso {A : Scheme.{u}} (a : A ⟶ A) [IsIso a] (U : A.Opens)
    (hU : a ⁻¹ᵁ U = U) :
    ∃ a₀ : U.toScheme ⟶ U.toScheme, IsIso a₀ ∧ a₀ ≫ U.ι = U.ι ≫ a := by
  have hU' : inv a ⁻¹ᵁ U = U := by
    have h1 : (inv a ≫ a) ⁻¹ᵁ U = U := by simp
    rw [Scheme.Hom.comp_preimage, hU] at h1
    exact h1
  refine ⟨a.resLE U U hU.ge, ⟨(inv a).resLE U U hU'.ge, ?_, ?_⟩, Scheme.Hom.resLE_comp_ι _ _⟩
  · rw [← cancel_mono U.ι]
    simp
  · rw [← cancel_mono U.ι]
    simp

section FibrePower

variable {T V : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h] {s : ℕ}
  (e : Fin s → (V ≅ V)) (he : ∀ i, (e i).hom ≫ h = h)

/-- `ĝ^{(s)}` preserves `V^{(s)}_∘`. -/
private theorem preimage_iInf_smoothLocus_eq :
    (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom ⁻¹ᵁ
        (⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) =
      ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus := by
  apply SetLike.ext
  intro x
  show (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom x ∈
      (⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) ↔ _
  rw [mem_iInf_fin, mem_iInf_fin]
  refine forall_congr' fun j => ?_
  have hx : WidePullback.π (fun _ : Fin s => h) j
      ((widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom x) =
      (e j).hom (WidePullback.π (fun _ : Fin s => h) j x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    simp [widePullbackAut]
  show WidePullback.π (fun _ : Fin s => h) j
      ((widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom x) ∈
        h.smoothLocus ↔ _
  rw [hx]
  exact SetLike.ext_iff.mp (preimage_smoothLocus_eq_of_comp_eq h (e j).hom (he j))
    (WidePullback.π (fun _ : Fin s => h) j x)

/-- The coefficients of `E^{[i]}` are invariant under `ĝ^{(s)}` when `E` is `e_i`-invariant. -/
private theorem coeff_fibrePowerPullback_eq [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (i : Fin s) (E : QDivisor V)
    (hE : ∀ P P' : MMP.Mori.PrimeDivisor V, (e i).hom P'.genericPoint = P.genericPoint →
      E.coeff P' = E.coeff P)
    (Q Q' : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hQ : (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
      Q'.genericPoint = Q.genericPoint) :
    (fibrePowerPullback h i E).coeff Q' = (fibrePowerPullback h i E).coeff Q := by
  classical
  set ĝ := (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom with hĝ
  set V₀ : (widePullback T (fun _ : Fin s => V) (fun _ => h)).Opens :=
    ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus with hV₀def
  have hV₀ : ĝ ⁻¹ᵁ V₀ = V₀ := preimage_iInf_smoothLocus_eq h e he
  obtain ⟨g₀, hg₀iso, hg₀⟩ := exists_restrict_isIso ĝ V₀ hV₀
  obtain ⟨e₀, he₀iso, he₀⟩ := exists_restrict_isIso (e i).hom h.smoothLocus
    (preimage_smoothLocus_eq_of_comp_eq h _ (he i))
  haveI := hg₀iso
  haveI := he₀iso
  have hq := Scheme.Hom.resLE_comp_ι (WidePullback.π (fun _ : Fin s => h) i)
    (U := h.smoothLocus) (V := V₀) (iInf_le _ i)
  have hπ : ĝ ≫ WidePullback.π (fun _ : Fin s => h) i =
      WidePullback.π (fun _ : Fin s => h) i ≫ (e i).hom := by
    simp [hĝ, widePullbackAut]
  have hcomm : g₀ ≫ (WidePullback.π (fun _ : Fin s => h) i).resLE h.smoothLocus V₀ (iInf_le _ i)
      = (WidePullback.π (fun _ : Fin s => h) i).resLE h.smoothLocus V₀ (iInf_le _ i) ≫ e₀ := by
    rw [← cancel_mono h.smoothLocus.ι]
    simp only [Category.assoc, he₀, hq, reassoc_of% hq, reassoc_of% hg₀, hπ]
  have hgen : ∀ P : MMP.Mori.PrimeDivisor V₀.toScheme,
      (OpenWeilRestriction.primeDivisorMap V₀.ι P).genericPoint = V₀.ι P.genericPoint :=
    fun P => OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hclaim : ∃ X₀ : QDivisor V₀.toScheme, fibrePowerPullback h i E =
      Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap V₀.ι) X₀ ∧
      ∀ P P' : MMP.Mori.PrimeDivisor V₀.toScheme, g₀ P'.genericPoint = P.genericPoint →
        X₀.coeff P' = X₀.coeff P := by
    refine ⟨_, rfl, ?_⟩
    intro P P' hP
    split
    · rename_i hc
      split
      · rename_i hF
        haveI := hc.1
        haveI := hc.2.1
        haveI := hc.2.2.1
        haveI := hc.2.2.2.1
        haveI := hc.2.2.2.2
        haveI : CompactSpace h.smoothLocus.toScheme := by
          haveI : IsNoetherian V := ⟨⟩
          exact isCompact_iff_compactSpace.mp
            (TopologicalSpace.NoetherianSpace.isCompact (h.smoothLocus : Set V))
        have hBinv : ∀ G G' : MMP.Mori.PrimeDivisor h.smoothLocus.toScheme,
            e₀ G'.genericPoint = G.genericPoint →
            (E.restrictOpen h.smoothLocus).coeff G' = (E.restrictOpen h.smoothLocus).coeff G := by
          intro G G' hG
          rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_restrictOpen]
          apply hE
          have hgen' : ∀ G : MMP.Mori.PrimeDivisor h.smoothLocus.toScheme,
              MMP.Mori.PrimeDivisor.genericPoint
                (OpenWeilRestriction.primeDivisorMap h.smoothLocus.ι G) =
                h.smoothLocus.ι G.genericPoint :=
            fun G => OpenWeilRestriction.genericPoint_primeDivisorMap _ _
          rw [hgen' G', hgen' G, ← Scheme.Hom.comp_apply, ← he₀, Scheme.Hom.comp_apply, hG]
        exact coeff_qpullback_eq_of_comm _ g₀ e₀ hcomm hF.1 hBinv hF.2 P P' hP
      · simp
    · simp
  obtain ⟨X₀, hX₀, hX₀inv⟩ := hclaim
  have hmem : ∀ x, ĝ x ∈ V₀ ↔ x ∈ V₀ := fun x => SetLike.ext_iff.mp hV₀ x
  have hinj := OpenWeilRestriction.primeDivisorMap_injective V₀.ι
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply, hX₀]
  have hQ₀ : ĝ (AlgebraicGeometry.PrimeDivisor.genericPoint Q') =
      AlgebraicGeometry.PrimeDivisor.genericPoint Q := hQ
  have hgen0 : ∀ P : AlgebraicGeometry.PrimeDivisor V₀.toScheme,
      AlgebraicGeometry.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap V₀.ι P) =
        V₀.ι (AlgebraicGeometry.PrimeDivisor.genericPoint P) :=
    fun P => OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hmemV : ∀ x : V₀.toScheme, V₀.ι x ∈ V₀ := fun x => by
    have : V₀.ι x ∈ Set.range V₀.ι := Set.mem_range_self _
    rwa [Scheme.Opens.range_ι] at this
  by_cases hQr : Q ∈ Set.range (OpenWeilRestriction.primeDivisorMap V₀.ι)
  · obtain ⟨P, rfl⟩ := hQr
    have hQ'r : Q' ∈ Set.range (OpenWeilRestriction.primeDivisorMap V₀.ι) := by
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff, Scheme.Opens.range_ι]
      refine (hmem _).mp ?_
      rw [hQ₀, hgen0 P]
      exact hmemV _
    obtain ⟨P', rfl⟩ := hQ'r
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj]
    apply hX₀inv P P'
    apply V₀.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hg₀, Scheme.Hom.comp_apply]
    rw [hgen0 P', hgen0 P] at hQ₀
    exact hQ₀
  · have hQ'r : Q' ∉ Set.range (OpenWeilRestriction.primeDivisorMap V₀.ι) := by
      intro hQ'r
      apply hQr
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff, Scheme.Opens.range_ι]
      rw [OpenWeilRestriction.mem_range_primeDivisorMap_iff, Scheme.Opens.range_ι] at hQ'r
      rw [← hQ₀]
      exact (hmem _).mpr hQ'r
    rw [Finsupp.mapDomain_notin_range _ _ hQr, Finsupp.mapDomain_notin_range _ _ hQ'r]

end FibrePower

end Aux

/-- **Automorphisms of fibre powers.** Let `e_i` (`i : Fin s`) be
automorphisms of `V` over `T`, let `V^{(s)}` be the `s`-th fibre power of `h : V ⟶ T`, with
projections `p_i = WidePullback.π`, `h^{(s)} = WidePullback.base`, the open subset
`V^{(s)}_∘ = ⋂ⱼ pⱼ⁻¹(V^sm)` and the automorphism `ĝ^{(s)} = widePullbackAut e`. Then
1. `ĝ^{(s)} ≫ h^{(s)} = h^{(s)}`;
2. `ĝ^{(s)} ≫ p_i = p_i ≫ e_i`;
3. `ĝ'^{(s)} ≫ ĝ^{(s)} = ĝ''^{(s)}` for families with `e'_i ≫ e_i = e''_i`;
4. `ĝ^{(s)}` preserves `V^{(s)}_∘`;
5. for a `ℚ`-divisor `E` on `V` with `e_i^* E = E`, `(ĝ^{(s)})^* E^{[i]} = E^{[i]}`;
6. if every `e_i` also lies over `X` (`e_i ≫ p = p`), then `(ĝ^{(s)})^* K^{(s)} = K^{(s)}`.
Here `φ^* D = D` means that `D` has the same coefficient at `P'` as at `P` whenever
`φ(η_{P'}) = η_P`. -/
@[mmp "lem_msp_power_generation_eigenprojector_power_pullback"]
public theorem coeff_fibrePowerRelativeCanonicalDivisor_eq_of_widePullbackAut {k : Type u}
    [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] {n nT : ℕ}
    (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h]
    [LocallyOfFinitePresentation h] (s : ℕ) (e : Fin s → (V ≅ V))
    (he : ∀ i, (e i).hom ≫ h = h) :
    -- (1) `h^{(s)} ∘ ĝ^{(s)} = h^{(s)}`
    (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom ≫
        WidePullback.base (fun _ : Fin s => h) = WidePullback.base (fun _ : Fin s => h) ∧
    -- (2) `p_i ∘ ĝ^{(s)} = e_i ∘ p_i`
    (∀ i, (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom ≫
        WidePullback.π (fun _ : Fin s => h) i =
          WidePullback.π (fun _ : Fin s => h) i ≫ (e i).hom) ∧
    -- (3) `ĝ^{(s)} ∘ ĝ'^{(s)} = (gg')^{(s)}`
    (∀ (e' e'' : Fin s → (V ≅ V)) (he' : ∀ i, (e' i).hom ≫ h = h)
        (he'' : ∀ i, (e'' i).hom ≫ h = h), (∀ i, (e' i).hom ≫ (e i).hom = (e'' i).hom) →
      (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e' he').hom ≫
          (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom =
        (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e'' he'').hom) ∧
    -- (4) `ĝ^{(s)}` preserves `V^{(s)}_∘`
    (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom ⁻¹ᵁ
        (⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) =
      ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus ∧
    -- (5) `e_i^* E = E` implies `(ĝ^{(s)})^* E^{[i]} = E^{[i]}`
    (∀ (i : Fin s) (E : QDivisor V),
      (∀ P P' : Mori.PrimeDivisor V, (e i).hom P'.genericPoint = P.genericPoint →
        E.coeff P' = E.coeff P) →
      ∀ Q Q' : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
            Q'.genericPoint = Q.genericPoint →
          (fibrePowerPullback h i E).coeff Q' = (fibrePowerPullback h i E).coeff Q) ∧
    -- (6) `(ĝ^{(s)})^* K^{(s)} = K^{(s)}` for automorphisms over `X`
    ((∀ i, (e i).hom ≫ p = p) →
      ∀ Q Q' : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
            Q'.genericPoint = Q.genericPoint →
          (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff Q' =
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff Q) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [widePullbackAut]
  · intro i
    simp [widePullbackAut]
  · intro e' e'' he' he'' hee
    refine WidePullback.hom_ext (fun _ : Fin s => h) _ _ (fun j => ?_) (by simp [widePullbackAut])
    simp [widePullbackAut, ← hee j]
  · exact preimage_iInf_smoothLocus_eq h e he
  · intro i E hE Q Q' hQ
    exact coeff_fibrePowerPullback_eq h e he i E hE Q Q' hQ
  · intro hpe Q Q' hQ
    have hK : ∀ i : Fin s, ∀ P P' : MMP.Mori.PrimeDivisor V,
        (e i).hom P'.genericPoint = P.genericPoint →
        (Divisor.toQDivisor (relativeCanonicalDivisor sX Ω ωT hωT p h)).coeff P' =
          (Divisor.toQDivisor (relativeCanonicalDivisor sX Ω ωT hωT p h)).coeff P := by
      intro i P P' hP
      rw [Divisor.coeff_toQDivisor, Divisor.coeff_toQDivisor,
        coeff_relativeCanonicalDivisor_eq_of_isIso sX Ω ωT hωT p h (e i).hom (he i) (hpe i) P P' hP]
    unfold fibrePowerRelativeCanonicalDivisor
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := coeff_fibrePowerPullback_eq h e he i _ (hK i) Q Q' hQ
    simpa only [DivisorWithCoeffs.coeff_apply] using this

end MMP.Flips

end
