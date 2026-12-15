module
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.LineBundle

/-!
# Pulling back a section of a Cartier divisorial sheaf

Let `X` and `Y` be locally Noetherian normal schemes, `M` a Cartier divisor on `X` and
`g : Y ⟶ X` a morphism mapping the generic point of every irreducible component of `Y` outside
`Supp M`, so that the pull-back `L = g^* M` is defined. A section `s` of `𝒪_X(M)` over an open
`Ω ⊆ X` pulls back to a section `t` of `𝒪_Y(L)` over `g⁻¹ Ω`: on the component `Y_i` with generic
point `η_i`, `t_i` is the image of the germ `s_{g(η_i)} ∈ 𝒪_{X, g(η_i)}` in `K(Y_i)`. Locally it is
the pull-back of `s` in a trivialization: whenever `e` generates `𝒪_X(M)` on `W ⊆ Ω` and
`s|_W = r · e`, then `t|_{g⁻¹ W} = g^*(r) · ε` for a generator `ε` of `𝒪_Y(L)` on `g⁻¹ W`
(namely `ε = (g^* e⁻¹)⁻¹`).

## Main results

* `Divisor.IsPullback.exists_pullback_divisorialSection`: a section `s` of `𝒪_X(M)` over `Ω`
  pulls back to a section `t` of `𝒪_Y(g^* M)` over `g⁻¹ Ω`, given componentwise by the germs of `s`
  and locally by `g^*(r) · ε` whenever `s|_W = r · e` for a generator `e` on `W`.

## Implementation notes

* A generator of `𝒪_X(M)` on `W` is a section `e` with `Intersection.IsTrivializingGenerator`: for
  every open `V ⊆ W`, `r ↦ r · e|_V` is a bijection `Γ(V, 𝒪_X) → Γ(V, 𝒪_X(M))`.
* `g^*(r)` is `g.app W r ∈ Γ(g⁻¹ W, 𝒪_Y)`.
* A section of `𝒪_X(D)` whose components are units and have order exactly `-D_E` along every prime
  divisor `E` meeting the open generates `𝒪_X(D)` there (algebraic Hartogs). The generator `ε` is
  built from such components, so no local equation of `L` on `g⁻¹ W` needs to be extended to a
  global unit of `K(Y)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace MMP.Mori

section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A section of `𝒪_X(D)` over `U` whose components are units, of order exactly `-D_E` along every
prime divisor `E` meeting `U`, generates `𝒪_X(D)` over `U` (algebraic Hartogs). -/
private theorem isTrivializingGenerator_of_valuation {D : Divisor X} {U : X.Opens}
    (e : D.divisorialSubmodule U)
    (hu : ∀ Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U}, IsUnit (e.1 Z))
    (hv : ∀ (E : PrimeDivisor X) (h : (E.support ∩ (U : Set X)).Nonempty),
      E.valuation (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩) =
        WithZero.exp (-D.coeff E)) :
    Intersection.IsTrivializingGenerator D.divisorialSheaf U e := by
  intro V hV
  refine ⟨fun r r' hrr' => ?_, fun φ => ?_⟩
  · apply toRationalFunctionsPresheaf_app_injective V
    funext Z
    have h1 := congrFun (congrArg Subtype.val hrr') Z
    exact ((hu ⟨Z.1, hV Z.2⟩).mul_left_inj).mp h1
  · let φ' : D.divisorialSubmodule V := φ
    let ψ : ToType ((rationalFunctionsPresheaf X).obj (op V)) := fun Z =>
      φ'.1 Z * Ring.inverse (e.1 ⟨Z.1, hV Z.2⟩)
    have hψ0 : (0 : Divisor X).IsDivisorialSection V ψ := by
      intro E hE
      have hEU : (E.support ∩ (U : Set X)).Nonempty :=
        hE.mono (Set.inter_subset_inter_right _ hV)
      have h1 := φ'.2 E hE
      have hunit := hu ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩
      have hval := hv E hEU
      have h2 : E.OrdGE (D.coeff E)
          (Ring.inverse (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩)) := by
        right
        have hm : E.valuation (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩) *
            E.valuation (Ring.inverse
              (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩)) = 1 := by
          rw [← map_mul, Ring.mul_inverse_cancel _ hunit, map_one]
        rw [hval] at hm
        have hexp : WithZero.exp (D.coeff E) * WithZero.exp (-D.coeff E) = 1 := by
          rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        refine le_of_eq ?_
        calc WithZero.exp (D.coeff E)
            = WithZero.exp (D.coeff E) * 1 := (mul_one _).symm
          _ = WithZero.exp (D.coeff E) * (WithZero.exp (-D.coeff E) *
              E.valuation (Ring.inverse
                (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩))) := by
            rw [hm]
          _ = (WithZero.exp (D.coeff E) * WithZero.exp (-D.coeff E)) *
              E.valuation (Ring.inverse
                (e.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEU⟩)) :=
            (mul_assoc _ _ _).symm
          _ = _ := by rw [hexp, one_mul]
      refine (h1.mul h2).mono ?_
      rw [DivisorWithCoeffs.coeff_zero]
      omega
    obtain ⟨r, hr⟩ := hψ0.exists_eq
    refine ⟨r, Subtype.ext (funext fun Z => ?_)⟩
    have h1 : X.presheaf.germ V _ Z.2 r = φ'.1 Z * Ring.inverse (e.1 ⟨Z.1, hV Z.2⟩) :=
      congrFun hr Z
    change X.presheaf.germ V _ Z.2 r * e.1 ⟨Z.1, hV Z.2⟩ = φ'.1 Z
    rw [h1, mul_assoc, Ring.inverse_mul_cancel _ (hu ⟨Z.1, hV Z.2⟩), mul_one]

/-- For a local equation `f` of `D` on `W`, the section `f⁻¹` generates `𝒪_X(D)` over `W`. -/
private theorem exists_isTrivializingGenerator_of_isLocalEquation {D : Divisor X} {W : X.Opens}
    {f : (RationalFunctions X)ˣ} (hf : D.IsLocalEquation W f) :
    ∃ e : Γ(D.divisorialSheaf, W), Intersection.IsTrivializingGenerator D.divisorialSheaf W e ∧
      ∀ Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ W},
        (show D.divisorialSubmodule W from e).1 Z =
          ((f⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) Z.1 := by
  have he : D.IsDivisorialSection W
      (fun Z => ((f⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) Z.1) := by
    intro E hE
    right
    have := E.valuation_component f⁻¹
    rw [PrimeDivisor.ord_inv, ← hf E hE] at this
    exact this.ge
  refine ⟨(⟨_, he⟩ : D.divisorialSubmodule W), isTrivializingGenerator_of_valuation ⟨_, he⟩
    (fun Z => Pi.isUnit_iff.mp f⁻¹.isUnit Z.1) (fun E hE => ?_), fun Z => rfl⟩
  have := E.valuation_component f⁻¹
  rw [PrimeDivisor.ord_inv, ← hf E hE] at this
  exact this

/-- Two generators of `𝒪_X(D)` differ by a unit of `Γ(V, 𝒪_X)` on `V`. -/
private theorem exists_unit_eq_mul_of_isTrivializingGenerator {D : Divisor X}
    {W W₀ V : X.Opens} {e : Γ(D.divisorialSheaf, W)}
    (he : Intersection.IsTrivializingGenerator D.divisorialSheaf W e)
    {f : (RationalFunctions X)ˣ} (hf : D.IsLocalEquation W₀ f) (hVW : V ≤ W) (hVW₀ : V ≤ W₀) :
    ∃ u : Γ(X, V)ˣ, ∀ Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ V},
      (show D.divisorialSubmodule W from e).1 ⟨Z.1, hVW Z.2⟩ =
        X.presheaf.germ V _ Z.2 (u : Γ(X, V)) *
          ((f⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) Z.1 := by
  obtain ⟨g, hg, hgval⟩ := exists_isTrivializingGenerator_of_isLocalEquation (hf.mono hVW₀)
  let G : Γ(D.divisorialSheaf, V) := D.divisorialSheaf.presheaf.map (homOfLE le_rfl).op g
  let Ê : Γ(D.divisorialSheaf, V) := D.divisorialSheaf.presheaf.map (homOfLE hVW).op e
  obtain ⟨r, hr1⟩ : ∃ r : Γ(X, V), r • Ê = G := (he V hVW).2 G
  obtain ⟨r', hr2⟩ : ∃ r' : Γ(X, V), r' • G = Ê := (hg V le_rfl).2 Ê
  have hrr : r * r' = 1 := by
    apply ((hg V le_rfl).1)
    show (r * r') • G = (1 : Γ(X, V)) • G
    rw [mul_smul, hr2, hr1, one_smul]
  refine ⟨⟨r', r, (mul_comm r' r).trans hrr, hrr⟩, fun Z => ?_⟩
  have h1 : (show D.divisorialSubmodule W from e).1 ⟨Z.1, hVW Z.2⟩ =
      X.presheaf.germ V _ Z.2 r' * (show D.divisorialSubmodule V from g).1 Z :=
    (congrArg (fun m : Γ(D.divisorialSheaf, V) => (show D.divisorialSubmodule V from m).1 Z)
      hr2).symm
  exact h1.trans (by rw [hgval Z])

/-- The component of a point `x ∈ U`: the generic point of the irreducible component through `x`
lies in `U`. -/
private theorem componentGenericPoint_pointComponent_mem {U : X.Opens} {x : X} (hx : x ∈ U) :
    componentGenericPoint X (pointComponent x) ∈ U :=
  (genericPoint_mem_iff _ U).mpr ⟨x, hx, mem_pointComponent x⟩

/-- The value of a section of `𝒪_X(D)` on the component through `x`. -/
private def valAt {D : Divisor X} {U : X.Opens} (φ : Γ(D.divisorialSheaf, U)) {x : X}
    (hx : x ∈ U) : X.presheaf.stalk (componentGenericPoint X (pointComponent x)) :=
  (show D.divisorialSubmodule U from φ).1 ⟨pointComponent x, componentGenericPoint_pointComponent_mem hx⟩

private theorem valAt_smul {D : Divisor X} {U : X.Opens} (φ : Γ(D.divisorialSheaf, U))
    (r : Γ(X, U)) {x : X} (hx : x ∈ U) :
    valAt (r • φ : Γ(D.divisorialSheaf, U)) hx =
      (stalkToRationalFunctions X (mem_pointComponent x)).hom (X.presheaf.germ U x hx r) *
        valAt φ hx := by
  change X.presheaf.germ U _ (componentGenericPoint_pointComponent_mem hx) r * _ = _
  rw [← TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx
    ((isGenericPoint_componentGenericPoint X (pointComponent x)).specializes
      (mem_pointComponent x))]
  rfl

private theorem valAt_eq_of_smul {M : Divisor X} {Ω W : X.Opens} (hW : W ≤ Ω)
    {s : Γ(M.divisorialSheaf, Ω)} {e : Γ(M.divisorialSheaf, W)} {r : Γ(X, W)}
    (hsr : M.divisorialSheaf.presheaf.map (homOfLE hW).op s = r • e) {x : X} (hxW : x ∈ W) :
    valAt s (hW hxW) =
      (stalkToRationalFunctions X (mem_pointComponent x)).hom (X.presheaf.germ W x hxW r) *
        valAt e hxW := by
  rw [← valAt_smul]
  exact congrArg (fun m : Γ(M.divisorialSheaf, W) => valAt m hxW) hsr

/-- Compare a generator `e` of `𝒪_X(M)` on `W` with the generator `f⁻¹` coming from a local
equation `f` of `M` on `W₀`: on every point of `W ⊓ W₀` outside the support, the stalk of `e`
is the image of `u · a⁻¹`, where `a` is the unit of the stalk with image `f`. -/
private theorem exists_unit_forall_stalk {M : Divisor X} {W W₀ : X.Opens}
    {e : Γ(M.divisorialSheaf, W)}
    (he : Intersection.IsTrivializingGenerator M.divisorialSheaf W e)
    {f : (RationalFunctions X)ˣ} (hf : M.IsLocalEquation W₀ f) :
    ∃ u : Γ(X, W ⊓ W₀)ˣ, ∀ (x : X) (hxV : x ∈ W ⊓ W₀) (a : (X.presheaf.stalk x)ˣ),
      (stalkToRationalFunctions X (mem_pointComponent x)).hom a =
        (f : RationalFunctions X) (pointComponent x) →
      (stalkToRationalFunctions X (mem_pointComponent x)).hom
        ((Units.map (X.presheaf.germ (W ⊓ W₀) x hxV).hom.toMonoidHom u * a⁻¹ :
          (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) = valAt e hxV.1 := by
  obtain ⟨u, hu⟩ := exists_unit_eq_mul_of_isTrivializingGenerator he hf inf_le_left inf_le_right
  refine ⟨u, fun x hxV a ha => ?_⟩
  have hZV : componentGenericPoint X (pointComponent x) ∈ W ⊓ W₀ :=
    componentGenericPoint_pointComponent_mem hxV
  have h1 := hu ⟨pointComponent x, hZV⟩
  have hspec := (isGenericPoint_componentGenericPoint X (pointComponent x)).specializes
    (mem_pointComponent x)
  have h2 : (stalkToRationalFunctions X (mem_pointComponent x)).hom
      ((X.presheaf.germ (W ⊓ W₀) x hxV).hom (u : Γ(X, W ⊓ W₀))) =
        X.presheaf.germ (W ⊓ W₀) _ hZV (u : Γ(X, W ⊓ W₀)) :=
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hxV hspec _
  have hfZ : IsUnit ((f : RationalFunctions X) (pointComponent x)) :=
    Pi.isUnit_iff.mp f.isUnit _
  have h4 : ((f⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) (pointComponent x) *
      (f : RationalFunctions X) (pointComponent x) = 1 := by
    rw [← Pi.mul_apply, ← Units.val_mul, inv_mul_cancel]
    rfl
  have h5 : (stalkToRationalFunctions X (mem_pointComponent x)).hom
      (a⁻¹ : (X.presheaf.stalk x)ˣ).val * (f : RationalFunctions X) (pointComponent x) = 1 := by
    rw [← ha, ← map_mul, Units.inv_mul, map_one]
  have h3 : (stalkToRationalFunctions X (mem_pointComponent x)).hom
      (a⁻¹ : (X.presheaf.stalk x)ˣ).val =
      ((f⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) (pointComponent x) :=
    hfZ.mul_left_inj.mp (h5.trans h4.symm)
  rw [Units.val_mul, map_mul]
  change (stalkToRationalFunctions X (mem_pointComponent x)).hom
      ((X.presheaf.germ (W ⊓ W₀) x hxV).hom (u : Γ(X, W ⊓ W₀))) *
    (stalkToRationalFunctions X (mem_pointComponent x)).hom (a⁻¹ : (X.presheaf.stalk x)ˣ).val = _
  rw [h2, h3]
  exact h1.symm

/-- At a point outside the support of a Cartier divisor `M`, a generator of `𝒪_X(M)` has unit
stalk. -/
private theorem exists_unit_valAt {M : Divisor X} (hM : M.IsCartier) {W : X.Opens}
    {e : Γ(M.divisorialSheaf, W)}
    (he : Intersection.IsTrivializingGenerator M.divisorialSheaf W e) {x : X} (hxW : x ∈ W)
    (hx : x ∉ M.supp) :
    ∃ c : (X.presheaf.stalk x)ˣ,
      (stalkToRationalFunctions X (mem_pointComponent x)).hom c.val = valAt e hxW := by
  obtain ⟨W₀, hxW₀, f, hf⟩ := hM x
  obtain ⟨u, hu⟩ := exists_unit_forall_stalk he hf
  obtain ⟨a, ha⟩ := hf.exists_unit_stalk hxW₀ hx (mem_pointComponent x)
  exact ⟨_, hu x ⟨hxW, hxW₀⟩ a ha⟩

end Aux

section Pullback

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] {M : Divisor X} (hM : M.IsCartier) {g : Y ⟶ X}
  {hB : ∀ Z : irreducibleComponents Y, g (componentGenericPoint Y Z) ∉ M.supp}
  {L : Divisor Y} (hL : M.IsPullback g hB L)

include hM hL in
/-- The pulled-back stalk of a generator of `𝒪_X(M)` has order exactly `-L_E` along `E`. -/
private theorem valuation_stalkMap_eq {W : X.Opens} {e : Γ(M.divisorialSheaf, W)}
    (he : Intersection.IsTrivializingGenerator M.divisorialSheaf W e) (E : PrimeDivisor Y)
    (hy : g E.genericPoint ∈ W) (hxW : g (componentGenericPoint Y E.component) ∈ W)
    (c : (X.presheaf.stalk (g (componentGenericPoint Y E.component)))ˣ)
    (hc : (stalkToRationalFunctions X (mem_pointComponent _)).hom c.val = valAt e hxW) :
    E.valuation ((g.stalkMap (componentGenericPoint Y E.component)).hom c.val) =
      WithZero.exp (-L.coeff E) := by
  obtain ⟨W₀, hyW₀, f, hf⟩ := hM (g E.genericPoint)
  obtain ⟨u, hu⟩ := exists_unit_forall_stalk he hf
  have hxspec : g (componentGenericPoint Y E.component) ⤳ g E.genericPoint :=
    g.base.hom.map_specializes E.specializes_genericPoint
  have hxW₀ : g (componentGenericPoint Y E.component) ∈ W₀ := hxspec.mem_open W₀.isOpen hyW₀
  have hxV : g (componentGenericPoint Y E.component) ∈ W ⊓ W₀ := ⟨hxW, hxW₀⟩
  have hyV : E.genericPoint ∈ g ⁻¹ᵁ (W ⊓ W₀) := ⟨hy, hyW₀⟩
  obtain ⟨a, ha⟩ := hf.exists_unit_stalk hxW₀ (hB E.component) (mem_pointComponent _)
  have hca : c = Units.map (X.presheaf.germ (W ⊓ W₀) _ hxV).hom.toMonoidHom u * a⁻¹ :=
    Units.ext (stalkToRationalFunctions_injective (mem_pointComponent _)
      (hc.trans (hu _ hxV a ha).symm))
  have hpc : pullbackComponent g hB hf E.component hxW₀ =
      Units.map (g.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom a :=
    pullbackComponent_eq hB hf hxW₀ (mem_pointComponent _) a ha
  have hLE : L.coeff E = E.ordUnit (pullbackComponent g hB hf E.component hxW₀) :=
    hL W₀ f hf E ((E.genericPoint_mem_iff (g ⁻¹ᵁ W₀)).mp hyW₀)
  have hinv : ∀ v : (Y.presheaf.stalk (componentGenericPoint Y E.component))ˣ,
      E.ordUnit v⁻¹ = -E.ordUnit v := fun v => by
    have := E.ordUnit_mul v v⁻¹
    rw [mul_inv_cancel, PrimeDivisor.ordUnit_one] at this
    omega
  have hord1 : E.ordUnit
      (Units.map (g.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom
        (Units.map (X.presheaf.germ (W ⊓ W₀) _ hxV).hom.toMonoidHom u)) = 0 := by
    refine E.ordUnit_eq_zero_of_isUnit
      (a := Y.presheaf.germ (g ⁻¹ᵁ (W ⊓ W₀)) E.genericPoint hyV (g.app (W ⊓ W₀) u))
      ((u.isUnit.map (g.app (W ⊓ W₀)).hom).map _) ?_
    have h1 := g.germ_stalkMap_apply (W ⊓ W₀) (componentGenericPoint Y E.component) hxV
      (u : Γ(X, W ⊓ W₀))
    have h2 := TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hyV
      E.specializes_genericPoint (g.app (W ⊓ W₀) (u : Γ(X, W ⊓ W₀)))
    exact h2.trans h1.symm
  have key := E.valuation_eq_exp_ordUnit
    (Units.map (g.stalkMap (componentGenericPoint Y E.component)).hom.toMonoidHom c)
  refine key.trans ?_
  congr 1
  rw [hca, map_mul, map_inv, ← hpc, PrimeDivisor.ordUnit_mul, hord1, hinv, ← hLE, zero_add]

include hM hL in
/-- The generator `ε` of `𝒪_Y(L)` over `g⁻¹ W` attached to a generator `e` of `𝒪_X(M)` over `W`,
together with the identity `t = g^*(r) · ε`, for a family `a` of germs of `s`. -/
private theorem exists_generator_pullback {Ω : X.Opens} (s : Γ(M.divisorialSheaf, Ω))
    (a : ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ g ⁻¹ᵁ Ω},
      X.presheaf.stalk (g (componentGenericPoint Y Z.1)))
    (ha : ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ g ⁻¹ᵁ Ω},
      (stalkToRationalFunctions X (mem_pointComponent _)).hom (a Z) =
        valAt s (show g (componentGenericPoint Y Z.1) ∈ Ω from Z.2))
    {W : X.Opens} (hW : W ≤ Ω) {e : Γ(M.divisorialSheaf, W)}
    (he : Intersection.IsTrivializingGenerator M.divisorialSheaf W e) (r : Γ(X, W))
    (hsr : M.divisorialSheaf.presheaf.map (homOfLE hW).op s = r • e) :
    ∃ ε : Γ(L.divisorialSheaf, g ⁻¹ᵁ W),
      Intersection.IsTrivializingGenerator L.divisorialSheaf (g ⁻¹ᵁ W) ε ∧
      ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ g ⁻¹ᵁ W},
        (g.stalkMap (componentGenericPoint Y Z.1)).hom (a ⟨Z.1, g.preimage_mono hW Z.2⟩) =
          Y.presheaf.germ (g ⁻¹ᵁ W) _ Z.2 (g.app W r) *
            (show L.divisorialSubmodule (g ⁻¹ᵁ W) from ε).1 Z := by
  have hP : ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ g ⁻¹ᵁ W},
      ∃ c : (X.presheaf.stalk (g (componentGenericPoint Y Z.1)))ˣ,
        (stalkToRationalFunctions X (mem_pointComponent _)).hom c.val =
          valAt e (show g (componentGenericPoint Y Z.1) ∈ W from Z.2) := fun Z =>
    exists_unit_valAt hM he Z.2 (hB Z.1)
  choose c hc using hP
  let ε₀ : ToType ((rationalFunctionsPresheaf Y).obj (op (g ⁻¹ᵁ W))) := fun Z =>
    (g.stalkMap (componentGenericPoint Y Z.1)).hom (c Z).val
  have hε : ∀ (E : PrimeDivisor Y) (h : (E.support ∩ ((g ⁻¹ᵁ W : Y.Opens) : Set Y)).Nonempty),
      E.valuation (ε₀ ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩) =
        WithZero.exp (-L.coeff E) := by
    intro E h
    have hy : g E.genericPoint ∈ W := (E.genericPoint_mem_iff (g ⁻¹ᵁ W)).mpr h
    exact valuation_stalkMap_eq hM hL he E hy _
      (c ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩)
      (hc ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩)
  have hsec : L.IsDivisorialSection (g ⁻¹ᵁ W) ε₀ := fun E h => Or.inr (le_of_eq (hε E h).symm)
  refine ⟨(⟨ε₀, hsec⟩ : L.divisorialSubmodule (g ⁻¹ᵁ W)),
    isTrivializingGenerator_of_valuation ⟨ε₀, hsec⟩
      (fun Z => (c Z).isUnit.map (g.stalkMap (componentGenericPoint Y Z.1)).hom) hε, fun Z => ?_⟩
  have hx : g (componentGenericPoint Y Z.1) ∈ W := Z.2
  have h1 : (stalkToRationalFunctions X (mem_pointComponent _)).hom
      (a ⟨Z.1, g.preimage_mono hW Z.2⟩) =
      (stalkToRationalFunctions X (mem_pointComponent _)).hom
        (X.presheaf.germ W _ hx r * (c Z).val) := by
    rw [ha, map_mul, hc Z]
    exact valAt_eq_of_smul hW hsr hx
  have h2 := stalkToRationalFunctions_injective (mem_pointComponent _) h1
  rw [h2, map_mul, g.germ_stalkMap_apply W (componentGenericPoint Y Z.1) hx r]

include hM hL in
/-- The statement of `Divisor.IsPullback.exists_pullback_divisorialSection`. -/
private theorem exists_pullback_section_aux {Ω : X.Opens} (s : Γ(M.divisorialSheaf, Ω)) :
    ∃ t : Γ(L.divisorialSheaf, g ⁻¹ᵁ Ω),
      ∀ (W : X.Opens) (hW : W ≤ Ω) (e : Γ(M.divisorialSheaf, W)),
        Intersection.IsTrivializingGenerator M.divisorialSheaf W e →
        ∀ r : Γ(X, W), M.divisorialSheaf.presheaf.map (homOfLE hW).op s = r • e →
          ∃ ε : Γ(L.divisorialSheaf, g ⁻¹ᵁ W),
            Intersection.IsTrivializingGenerator L.divisorialSheaf (g ⁻¹ᵁ W) ε ∧
              L.divisorialSheaf.presheaf.map (homOfLE (g.preimage_mono hW)).op t =
                g.app W r • ε := by
  have hA : ∀ Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ g ⁻¹ᵁ Ω},
      ∃ a : X.presheaf.stalk (g (componentGenericPoint Y Z.1)),
        (stalkToRationalFunctions X (mem_pointComponent _)).hom a =
          valAt s (show g (componentGenericPoint Y Z.1) ∈ Ω from Z.2) := by
    intro Z
    have hxΩ : g (componentGenericPoint Y Z.1) ∈ Ω := Z.2
    obtain ⟨W₀, hxW₀, f, hf⟩ := hM (g (componentGenericPoint Y Z.1))
    obtain ⟨e, he, -⟩ := exists_isTrivializingGenerator_of_isLocalEquation
      (hf.mono (inf_le_right : Ω ⊓ W₀ ≤ W₀))
    obtain ⟨r, hr⟩ := (he (Ω ⊓ W₀) le_rfl).2
      (M.divisorialSheaf.presheaf.map (homOfLE inf_le_left).op s)
    have hsr : M.divisorialSheaf.presheaf.map (homOfLE (inf_le_left : Ω ⊓ W₀ ≤ Ω)).op s =
        r • e := hr.symm
    obtain ⟨c, hc⟩ := exists_unit_valAt hM he (show _ ∈ Ω ⊓ W₀ from ⟨hxΩ, hxW₀⟩) (hB Z.1)
    refine ⟨X.presheaf.germ (Ω ⊓ W₀) _ ⟨hxΩ, hxW₀⟩ r * c.val, ?_⟩
    rw [map_mul, hc]
    exact (valAt_eq_of_smul inf_le_left hsr ⟨hxΩ, hxW₀⟩).symm
  choose a ha using hA
  let t₀ : ToType ((rationalFunctionsPresheaf Y).obj (op (g ⁻¹ᵁ Ω))) := fun Z =>
    (g.stalkMap (componentGenericPoint Y Z.1)).hom (a Z)
  have hlocal : ∀ (E : PrimeDivisor Y)
      (h : (E.support ∩ ((g ⁻¹ᵁ Ω : Y.Opens) : Set Y)).Nonempty),
      E.OrdGE (-L.coeff E) (t₀ ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩) := by
    intro E h
    have hy : g E.genericPoint ∈ Ω := (E.genericPoint_mem_iff (g ⁻¹ᵁ Ω)).mpr h
    obtain ⟨W₀, hyW₀, f, hf⟩ := hM (g E.genericPoint)
    obtain ⟨e, he, -⟩ := exists_isTrivializingGenerator_of_isLocalEquation
      (hf.mono (inf_le_right : Ω ⊓ W₀ ≤ W₀))
    obtain ⟨r, hr⟩ := (he (Ω ⊓ W₀) le_rfl).2
      (M.divisorialSheaf.presheaf.map (homOfLE inf_le_left).op s)
    have hsr : M.divisorialSheaf.presheaf.map (homOfLE (inf_le_left : Ω ⊓ W₀ ≤ Ω)).op s =
        r • e := hr.symm
    obtain ⟨ε, hε, hrel⟩ := exists_generator_pullback hM hL s a ha inf_le_left he r hsr
    have hEW : (E.support ∩ ((g ⁻¹ᵁ (Ω ⊓ W₀) : Y.Opens) : Set Y)).Nonempty :=
      (E.genericPoint_mem_iff (g ⁻¹ᵁ (Ω ⊓ W₀))).mp ⟨hy, hyW₀⟩
    let ε' : L.divisorialSubmodule (g ⁻¹ᵁ (Ω ⊓ W₀)) := ε
    have h1 := ((L.divisorialSubmodule (g ⁻¹ᵁ (Ω ⊓ W₀))).smul_mem (g.app (Ω ⊓ W₀) r) ε'.2) E hEW
    have h2 : E.OrdGE (-L.coeff E)
        (Y.presheaf.germ (g ⁻¹ᵁ (Ω ⊓ W₀)) _ (E.componentGenericPoint_mem_of_nonempty hEW)
          (g.app (Ω ⊓ W₀) r) *
          ε'.1 ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEW⟩) := h1
    have h3 := hrel ⟨E.component, E.componentGenericPoint_mem_of_nonempty hEW⟩
    change t₀ ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩ = _ at h3
    rw [h3]
    exact h2
  have hsec : L.IsDivisorialSection (g ⁻¹ᵁ Ω) t₀ := hlocal
  refine ⟨(⟨t₀, hsec⟩ : L.divisorialSubmodule (g ⁻¹ᵁ Ω)), fun W hW e he r hsr => ?_⟩
  obtain ⟨ε, hε, hrel⟩ := exists_generator_pullback hM hL s a ha hW he r hsr
  exact ⟨ε, hε, Subtype.ext (funext hrel)⟩

end Pullback

/-- **Pulling back a section of a Cartier divisorial sheaf.** Let `M` be a Cartier divisor on a
locally Noetherian normal scheme `X`, `g : Y ⟶ X` a morphism from a locally Noetherian normal
scheme mapping the generic point of every component of `Y` outside `Supp M`, and `L = g^* M`.
For every section `s` of `𝒪_X(M)` over an open `Ω`, there is a section `t` of `𝒪_Y(L)` over
`g⁻¹ Ω` such that whenever `e` generates `𝒪_X(M)` on an open `W ⊆ Ω` and `s|_W = r · e`, there
is a generator `ε` of `𝒪_Y(L)` on `g⁻¹ W` with `t|_{g⁻¹ W} = g^*(r) · ε`. -/
@[mmp "lem_bsl_free_part_free_pullback_section"]
public theorem Divisor.IsPullback.exists_pullback_divisorialSection {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {M : Divisor X} (hM : M.IsCartier) {g : Y ⟶ X}
    {hB : ∀ Z : irreducibleComponents Y, g (componentGenericPoint Y Z) ∉ M.supp}
    {L : Divisor Y} (hL : M.IsPullback g hB L) {Ω : X.Opens} (s : Γ(M.divisorialSheaf, Ω)) :
    ∃ t : Γ(L.divisorialSheaf, g ⁻¹ᵁ Ω),
      ∀ (W : X.Opens) (hW : W ≤ Ω) (e : Γ(M.divisorialSheaf, W)),
        Intersection.IsTrivializingGenerator M.divisorialSheaf W e →
        ∀ r : Γ(X, W), M.divisorialSheaf.presheaf.map (homOfLE hW).op s = r • e →
          ∃ ε : Γ(L.divisorialSheaf, g ⁻¹ᵁ W),
            Intersection.IsTrivializingGenerator L.divisorialSheaf (g ⁻¹ᵁ W) ε ∧
              L.divisorialSheaf.presheaf.map (homOfLE (g.preimage_mono hW)).op t =
                g.app W r • ε :=
  exists_pullback_section_aux hM hL s

end MMP.Mori
