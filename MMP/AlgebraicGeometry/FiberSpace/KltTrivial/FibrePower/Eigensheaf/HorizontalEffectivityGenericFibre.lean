module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.GenericFibreGeometricallyIntegral
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.NormalProjective
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.SmoothOffDivisor
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
public import MMP.AlgebraicGeometry.Analytic.PluriformIntegrableGauge
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
# Horizontal effectivity on a fibre power is a condition on the generic fibre

Let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model, `η` the generic point of `T`,
`κ = κ(η)` and `V_η` the generic fibre of `h`. Let `K_{V/T}` be the relative canonical divisor,
`N = 𝒪_V(K_{V/T})|_{V_η}`, and `V_η^s = V_η ×_κ ⋯ ×_κ V_η` (`s` factors), with projections `p_i`.
Then `V_η` is smooth, proper and geometrically integral over `κ`, `N` is invertible, and
`V_η^s` is the generic fibre of `h^{(s)} : V^{(s)} → T`; it is integral with function field
`k(V^{(s)})` and lies in `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)`. The spaces `H = H⁰(V_η, N)` and
`H^{(s)} = H⁰(V_η^s, p_1^*N ⊗ ⋯ ⊗ p_s^*N)` are finite-dimensional over `κ`, and a non-zero
rational function `u` on `V^{(s)}` satisfies `ord_Q(u) + coeff_Q(K^{(s)}) ≥ 0` for every prime
divisor `Q` of `V^{(s)}` horizontal over `T` if and only if `u ∈ H^{(s)}`; likewise a non-zero
rational function `u` on `V` satisfies `ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every horizontal
prime divisor `Q` of `V` if and only if `u ∈ H`.

## Main results

* `IsSemistableRootModel.horizontal_nonneg_iff_mem_divisorialSubmodule_genericFibre`: for a
  semistable root model, horizontal effectivity of `u + K^{(s)}` on `V^{(s)}`, and of `u + K_{V/T}`
  on `V`, is membership of `u` in the sections over the generic fibre.

## Implementation notes

* The generic fibre is `h.fiber η` with `h.fiberToSpecResidueField η : V_η ⟶ Spec κ(η)` and
  `h.fiberι η : V_η ⟶ V`. The power `V_η^s` is the wide pullback of `s` copies of
  `V_η ⟶ Spec κ(η)`, with projections `p_i = Limits.WidePullback.π`; the morphism
  `ι : V_η^s ⟶ V^{(s)}` is induced by the `p_i ≫ h.fiberι η`, and that `V_η^s` is the generic
  fibre of `h^{(s)}` is the statement that the square formed by `ι`, `h^{(s)}` and
  `Spec κ(η) ⟶ T` is cartesian.
* The invertible sheaf `N` is `𝒪_{V_η}(N_η)` for the restriction `N_η = K_{V/T}|_{V_η}`; on the
  normal integral scheme `V_η` it is invertible exactly when `N_η` is Cartier. The points of `V_η`
  are the points of `V` over `η`, with the same local rings, so `h.fiberι η` sends the generic
  point of each prime divisor `Q` of `V_η` to the generic point of a prime divisor `P` of `V`, and
  the restriction is the divisor with `coeff_Q(N_η) = coeff_P(K_{V/T})`. The lemma is stated for
  every divisor `N_η` on `V_η` with these coefficients; there is exactly one, the restriction
  `DivisorWithCoeffs.restrictAlong (h.fiberι η) K_{V/T}`. As `𝒪(∑ᵢ pᵢ^* N_η)` is `⊗ᵢ pᵢ^* 𝒪(N_η)`
  for a Cartier divisor, `H` and `H^{(s)}` are the global sections
  `Divisor.divisorialSubmodule … ⊤` of `𝒪(N_η)` and `𝒪(∑ᵢ pᵢ^* N_η)`, the pull-backs being
  `Divisor.pullback`. They are subspaces of the rational functions of `V_η` and `V_η^s`, identified
  with those of `V` and `V^{(s)}` by `functionFieldMap`.
* `κ` acts on sections over `V_η` and `V_η^s` through `Γ(Spec κ, ⊤) ⟶ Γ(-, ⊤)`. Finite
  dimensionality is stated as spanning by finitely many sections with coefficients in `κ`.
* The pull-backs `pᵢ^* N_η`, and the integrality of `V_η^s` and dominance of `ι` under which the
  map of function fields is defined, are part of the conclusion. The instance arguments on
  `V_η`, `V_η^s` and `V^{(s)}` (integrality of `V_η` and of `V^{(s)}`, normality, local
  noetherianity, quasi-compactness, dominance of `h.fiberι η`) are those needed to state
  pull-backs, orders and sections of divisors and maps of function fields; all hold for a
  semistable root model. The integrality of `V_η` is also implied by its geometric integrality.
* The map `p : V ⟶ X` along which `K_{V/T}` is formed is `π ∘ ρ`, with `π` the root cover; it is
  an argument with `p = π ∘ ρ`, so that its dominance can be an instance argument.
* [Ambro2004] works over `ℂ` and takes `s ≥ 1`. The lemma is stated over an algebraically closed
  field of characteristic zero, the generality of the results on fibre powers it rests on, and
  for every `s`: for `s = 0`, `V_η^0 = Spec κ`, `V^{(0)} = T`, `K^{(0)} = 0`, no prime divisor of
  `T` is horizontal over `T`, and both sides of the equivalence hold for every `u`.
  The hypotheses on `f` (`f_* 𝒪_X = 𝒪_Y`, `(b, φ)` normalized, `b ≥ 1`) are those under which
  the generic fibre of `h` is geometrically integral.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite

namespace MMP.Flips

open MMP.Mori

/-- The comparison `V_y^s ⟶ V^{(s)}` from the `s`-th fibre power of the fibre `h⁻¹(y)` to the
`s`-th fibre power of `h`. -/
private noncomputable def fibιPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) :
    widePullback (Spec (T.residueField y)) (fun _ : Fin s => h.fiber y)
      (fun _ => h.fiberToSpecResidueField y) ⟶ widePullback T (fun _ : Fin s => V) (fun _ => h) :=
  WidePullback.lift
    (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField y) ≫ T.fromSpecResidueField y)
    (fun i => WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField y) i ≫ h.fiberι y)
    (fun i => by
      have hc : h.fiberι y ≫ h = h.fiberToSpecResidueField y ≫ T.fromSpecResidueField y :=
        pullback.condition
      rw [Category.assoc, hc, ← Category.assoc, WidePullback.π_arrow])

/-- The morphism to the fibre `h⁻¹(y)` induced by compatible maps to `V` and to `Spec κ(y)`. -/
private noncomputable def fiberLift {T V : Scheme.{u}} (h : V ⟶ T) (y : T) {A : Scheme.{u}}
    (a : A ⟶ V) (b : A ⟶ Spec (T.residueField y)) (w : a ≫ h = b ≫ T.fromSpecResidueField y) :
    A ⟶ h.fiber y :=
  pullback.lift a b w

private theorem fiberLift_ι {T V : Scheme.{u}} (h : V ⟶ T) (y : T) {A : Scheme.{u}}
    (a : A ⟶ V) (b : A ⟶ Spec (T.residueField y)) (w : a ≫ h = b ≫ T.fromSpecResidueField y) :
    fiberLift h y a b w ≫ h.fiberι y = a := pullback.lift_fst a b w

private theorem fiberLift_snd {T V : Scheme.{u}} (h : V ⟶ T) (y : T) {A : Scheme.{u}}
    (a : A ⟶ V) (b : A ⟶ Spec (T.residueField y)) (w : a ≫ h = b ≫ T.fromSpecResidueField y) :
    fiberLift h y a b w ≫ h.fiberToSpecResidueField y = b := pullback.lift_snd a b w

private theorem fiber_hom_ext {T V : Scheme.{u}} (h : V ⟶ T) (y : T) {A : Scheme.{u}}
    {m m' : A ⟶ h.fiber y} (h1 : m ≫ h.fiberι y = m' ≫ h.fiberι y)
    (h2 : m ≫ h.fiberToSpecResidueField y = m' ≫ h.fiberToSpecResidueField y) : m = m' :=
  pullback.hom_ext h1 h2

private theorem fibιPow_π {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) (i : Fin s) :
    fibιPow h y s ≫ WidePullback.π (fun _ : Fin s => h) i =
      WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField y) i ≫ h.fiberι y := by
  simp [fibιPow]

private theorem fibιPow_base {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) :
    fibιPow h y s ≫ WidePullback.base (fun _ : Fin s => h) =
      WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField y) ≫
        T.fromSpecResidueField y := by
  simp [fibιPow]

/-- The `s`-th power of the fibre over `y` is the fibre of the `s`-th fibre power. -/
private theorem isPullback_fibιPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) :
    IsPullback (fibιPow h y s)
      (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField y))
      (WidePullback.base (fun _ : Fin s => h)) (T.fromSpecResidueField y) := by
  refine IsPullback.of_isLimit' ⟨fibιPow_base h y s⟩ ?_
  refine PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_
  · intro c
    refine WidePullback.lift c.snd (fun i => fiberLift h y (c.fst ≫ WidePullback.π _ i) c.snd ?_)
      ?_
    · rw [Category.assoc, WidePullback.π_arrow]
      exact c.condition
    · intro i
      exact fiberLift_snd _ _ _ _ _
  · intro c
    refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
    · rw [Category.assoc, fibιPow_π, WidePullback.lift_π_assoc, fiberLift_ι]
    · rw [Category.assoc, fibιPow_base, WidePullback.lift_base_assoc]
      exact c.condition.symm
  · intro c
    simp
  · intro c m hm1 hm2
    refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
    · rw [WidePullback.lift_π]
      refine fiber_hom_ext h y ?_ ?_
      · rw [fiberLift_ι, Category.assoc, ← fibιPow_π, ← Category.assoc, hm1]
      · rw [fiberLift_snd, Category.assoc, WidePullback.π_arrow]
        exact hm2
    · rw [WidePullback.lift_base]
      exact hm2

section GenFibre

/-- `ι : W ⟶ Z` is (isomorphic over `Z` to) the generic fibre of `π : Z ⟶ T`. -/
private def GenFibre {T Z W : Scheme.{u}} [IsIntegral T] (π : Z ⟶ T) (ι : W ⟶ Z) : Prop :=
  ∃ e : W ≅ π.fiber (genericPoint T), e.hom ≫ π.fiberι (genericPoint T) = ι

variable {T Z W : Scheme.{u}} [IsIntegral T] {π : Z ⟶ T} {ι : W ⟶ Z}

private theorem GenFibre.of_isPullback
    {b : W ⟶ Spec (T.residueField (genericPoint T))}
    (hP : IsPullback ι b π (T.fromSpecResidueField (genericPoint T))) : GenFibre π ι :=
  ⟨hP.isoPullback, hP.isoPullback_hom_fst⟩

private theorem GenFibre.refl (π : Z ⟶ T) : GenFibre π (π.fiberι (genericPoint T)) :=
  ⟨Iso.refl _, Category.id_comp _⟩

private theorem GenFibre.isIso_stalkMap (hι : GenFibre π ι) (x : W) :
    IsIso (ι.stalkMap x) := by
  obtain ⟨e, rfl⟩ := hι
  rw [Scheme.Hom.stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalkMap_fiberι_genericPoint' π (e.hom x))
    (IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom x)

private theorem GenFibre.coheight_eq (hι : GenFibre π ι) (x : W) :
    Order.coheight (ι x) = Order.coheight x := by
  obtain ⟨e, rfl⟩ := hι
  rw [Scheme.Hom.comp_apply, coheight_fiberι_genericPoint, coheight_eq_of_isOpenImmersion]

private theorem GenFibre.range_eq (hι : GenFibre π ι) :
    Set.range ι = π ⁻¹' {genericPoint T} := by
  obtain ⟨e, rfl⟩ := hι
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (Scheme.Hom.surjective e.hom), Set.image_univ]
  exact Scheme.Hom.range_fiberι π _

private theorem GenFibre.map_eq (hι : GenFibre π ι) (x : W) : π (ι x) = genericPoint T := by
  have : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [hι.range_eq] at this
  exact this

/-- A dominant morphism of irreducible schemes sends the generic point to the generic point. -/
private theorem map_genericPoint_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h1 := (genericPoint_spec X).image f.continuous
  have h2 : closure (f '' (Set.univ : Set X)) = Set.univ := by
    rw [Set.image_univ]
    exact (IsDominant.denseRange (f := f)).closure_eq
  rw [h2] at h1
  exact h1.eq (genericPoint_spec Y)

private theorem GenFibre.isIntegral [IsIntegral Z] [IsDominant π] (hι : GenFibre π ι) :
    IsIntegral W := by
  obtain ⟨e, -⟩ := hι
  haveI : IsIntegral (π.fiber (genericPoint T)) := by
    rw [← map_genericPoint_of_isDominant π]
    exact isIntegral_fiber_genericPoint π
  haveI : Nonempty W := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

private theorem GenFibre.isDominant [IsIntegral Z] [IsDominant π] (hι : GenFibre π ι) :
    IsDominant ι := by
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z => ?_
  have hz : genericPoint Z ∈ Set.range ι := by
    rw [hι.range_eq]
    exact map_genericPoint_of_isDominant π
  have : genericPoint Z ⤳ z := by
    rw [specializes_iff_mem_closure, (genericPoint_spec Z).def]; trivial
  exact closure_mono (Set.singleton_subset_iff.mpr hz) (specializes_iff_mem_closure.mp this)

private theorem bijective_functionFieldMap_of_isIso {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [IsIso (f.stalkMap (genericPoint X))] :
    Function.Bijective (functionFieldMap f) := by
  unfold functionFieldMap
  have : IsIso ((Y.presheaf.stalkCongr
      (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint X)) := inferInstance
  exact ConcreteCategory.bijective_of_isIso _

/-- A prime divisor is horizontal over an integral scheme exactly when its generic point lies
over the generic point. -/
private theorem isHorizontal_iff_map_genericPoint {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (P : MMP.Mori.PrimeDivisor X) : P.IsHorizontal π ↔ π P.genericPoint = genericPoint U := by
  have hs : (P.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  unfold MMP.Mori.PrimeDivisor.IsHorizontal
  rw [hs]
  constructor
  · intro h
    have h1 : Dense (closure {π P.genericPoint} : Set U) :=
      h.mono ((image_closure_subset_closure_image π.continuous).trans (by simp))
    have h2 : IsGenericPoint (π P.genericPoint) (Set.univ : Set U) := by
      simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
    exact ((genericPoint_spec U).eq h2).symm
  · intro h
    refine (dense_iff_closure_eq.mpr (genericPoint_spec U)).mono ?_
    rintro _ rfl
    exact ⟨P.genericPoint, subset_closure rfl, h⟩

/-- The prime divisor of `Z` whose generic point is the image of the generic point of a prime
divisor of the generic fibre. -/
private noncomputable def GenFibre.pd (hι : GenFibre π ι) (P : MMP.Mori.PrimeDivisor W) :
    MMP.Mori.PrimeDivisor Z :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne (ι P.genericPoint)
    ((hι.coheight_eq _).trans P.coheight_genericPoint)

private theorem GenFibre.genericPoint_pd (hι : GenFibre π ι) (P : MMP.Mori.PrimeDivisor W) :
    (hι.pd P).genericPoint = ι P.genericPoint :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

private theorem GenFibre.isHorizontal_pd (hι : GenFibre π ι) (P : MMP.Mori.PrimeDivisor W) :
    (hι.pd P).IsHorizontal π :=
  (isHorizontal_iff_map_genericPoint π _).2 (by rw [hι.genericPoint_pd]; exact hι.map_eq _)

private theorem GenFibre.exists_pd_eq (hι : GenFibre π ι) {Q : MMP.Mori.PrimeDivisor Z}
    (hQ : Q.IsHorizontal π) : ∃ P, hι.pd P = Q := by
  have h := (isHorizontal_iff_map_genericPoint π Q).1 hQ
  obtain ⟨x, hx⟩ : Q.genericPoint ∈ Set.range ι := by rw [hι.range_eq]; exact h
  have hc : Order.coheight x = 1 := by rw [← hι.coheight_eq, hx]; exact Q.coheight_genericPoint
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hc, ?_⟩
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  have e1 := hι.genericPoint_pd (AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hc)
  have e2 : Mori.PrimeDivisor.genericPoint (AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hc) =
      x := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  rw [e2] at e1
  exact e1.trans hx

private theorem presheaf_map_top_apply {W : Scheme.{u}} [IsIntegral W]
    (x : (rationalFunctionsPresheaf W).obj (op ⊤)) :
    (rationalFunctionsPresheaf W).map (homOfLE le_top : (⊤ : W.Opens) ⟶ ⊤).op x = x := by
  have : (homOfLE le_top : (⊤ : W.Opens) ⟶ ⊤) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **The horizontal dictionary.** Transport of the effectivity condition to the generic fibre. -/
private theorem GenFibre.dict [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [IsDominant π]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsDominant ι] (hι : GenFibre π ι)
    (Sg : QDivisor Z) (E : Divisor W)
    (hc : ∀ P : MMP.Mori.PrimeDivisor W, Sg.coeff (hι.pd P) = (E.coeff P : ℚ))
    (u : (RationalFunctions Z)ˣ) :
    (∀ Q : MMP.Mori.PrimeDivisor Z, Q.IsHorizontal π → 0 ≤ (Q.ord u : ℚ) + Sg.coeff Q) ↔
      (rationalFunctionsPresheafTopEquiv W).symm
        ((rationalFunctionsEquivFunctionField W).symm
          (functionFieldMap ι (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z)))) ∈
        E.divisorialSubmodule ⊤ := by
  haveI := hι.isIso_stalkMap (genericPoint W)
  have hne : functionFieldMap ι (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z))
      ≠ 0 := by
    refine (map_ne_zero_iff _ (bijective_functionFieldMap_of_isIso ι).1).2 ?_
    exact (u.isUnit.map (rationalFunctionsEquivFunctionField Z)).ne_zero
  have key := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' E ⊤
    (functionFieldMap ι (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z)))
  have key' : (rationalFunctionsPresheafTopEquiv W).symm
        ((rationalFunctionsEquivFunctionField W).symm
          (functionFieldMap ι (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z)))) ∈
        E.divisorialSubmodule ⊤ ↔ ∀ E' : MMP.Mori.PrimeDivisor W,
          functionFieldMap ι (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z)) = 0 ∨
          -E.coeff E' ≤ Scheme.ord (functionFieldMap ι
            (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z))) E'.genericPoint := by
    have h2 : ∀ E' : MMP.Mori.PrimeDivisor W, ((AlgebraicGeometry.PrimeDivisor.support E' :
        Set W) ∩ ((⊤ : W.Opens) : Set W)).Nonempty :=
      fun E' => ⟨E'.genericPoint, by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl,
        trivial⟩
    rw [presheaf_map_top_apply] at key
    rw [key]
    exact ⟨fun h E' => h E' (h2 E'), fun h E' _ => h E'⟩
  rw [key']
  have hord : ∀ P : MMP.Mori.PrimeDivisor W,
      Scheme.ord (functionFieldMap ι
        (rationalFunctionsEquivFunctionField Z (u : RationalFunctions Z))) P.genericPoint =
        (hι.pd P).ord u := by
    intro P
    haveI := hι.isIso_stalkMap P.genericPoint
    rw [MMP.Positivity.ord_functionFieldMap_of_isIso ι P (hι.pd P)
      (hι.genericPoint_pd P).symm,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
  constructor
  · intro h P
    right
    have := h (hι.pd P) (hι.isHorizontal_pd P)
    rw [hc P] at this
    rw [hord]
    have : (0 : ℚ) ≤ ((hι.pd P).ord u : ℚ) + (E.coeff P : ℚ) := this
    have : (0 : ℤ) ≤ (hι.pd P).ord u + E.coeff P := by exact_mod_cast this
    omega
  · intro h Q hQ
    obtain ⟨P, rfl⟩ := hι.exists_pd_eq hQ
    have := h P
    rw [hc P]
    rcases this with h0 | h1
    · exact absurd h0 hne
    · rw [hord] at h1
      have : (0 : ℤ) ≤ (hι.pd P).ord u + E.coeff P := by omega
      exact_mod_cast this

end GenFibre

section SmoothFibre

private theorem isPullback_fiber {T V : Scheme.{u}} (h : V ⟶ T) (y : T) :
    IsPullback (h.fiberι y) (h.fiberToSpecResidueField y) h (T.fromSpecResidueField y) :=
  IsPullback.of_hasPullback h (T.fromSpecResidueField y)

private theorem map_fiberι_apply {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (z : h.fiber y) :
    h (h.fiberι y z) = y := by
  rw [← Scheme.Hom.comp_apply, (isPullback_fiber h y).w, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

variable {T V : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h]

/-- If `h` is smooth over an open `U ∋ y`, the fibre over `y` is smooth over `κ(y)`. -/
private theorem smooth_fiberToSpecResidueField_of_smooth (U : T.Opens) (y : T) (hy : y ∈ U)
    [Smooth (h ∣_ U)] : Smooth (h.fiberToSpecResidueField y) := by
  let c : Spec (T.residueField y) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (T.fromSpecResidueField y) (by
      rw [Scheme.Opens.range_ι, Scheme.range_fromSpecResidueField]
      rintro _ rfl
      exact hy)
  have hc : c ≫ U.ι = T.fromSpecResidueField y := IsOpenImmersion.lift_fac _ _ _
  let a : h.fiber y ⟶ (h ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (h ⁻¹ᵁ U).ι (h.fiberι y) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      show h (h.fiberι y z) ∈ U
      rw [map_fiberι_apply]
      exact hy)
  have ha : a ≫ (h ⁻¹ᵁ U).ι = h.fiberι y := IsOpenImmersion.lift_fac _ _ _
  have hP : IsPullback a (h.fiberToSpecResidueField y) (h ∣_ U) c := by
    refine IsPullback.of_right (h₁₂ := (h ⁻¹ᵁ U).ι) (h₂₂ := U.ι) (v₁₃ := h) ?_ ?_
      (isPullback_morphismRestrict h U).flip
    · rw [ha, hc]
      exact isPullback_fiber h y
    · rw [← cancel_mono U.ι]
      simp only [Category.assoc, morphismRestrict_ι, hc]
      rw [← Category.assoc, ha]
      exact (isPullback_fiber h y).w
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hP inferInstance

/-- If `h` is smooth over an open `U ∋ y`, the points of the fibre over `y` lie in the smooth
locus of `h`. -/
private theorem fiberι_mem_smoothLocus_of_smooth (U : T.Opens) (y : T) (hy : y ∈ U)
    [Smooth (h ∣_ U)] (z : h.fiber y) : h.fiberι y z ∈ h.smoothLocus := by
  have hs : Smooth ((h ⁻¹ᵁ U).ι ≫ h) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have h1 := Scheme.Hom.preimage_smoothLocus_eq (h ⁻¹ᵁ U).ι h
  rw [Scheme.Hom.smoothLocus_eq_top ((h ⁻¹ᵁ U).ι ≫ h)] at h1
  have hmem : h.fiberι y z ∈ h ⁻¹ᵁ U := by
    show h (h.fiberι y z) ∈ U
    rw [map_fiberι_apply]
    exact hy
  have h2 : (⟨h.fiberι y z, hmem⟩ : (h ⁻¹ᵁ U).toScheme) ∈ (h ⁻¹ᵁ U).ι ⁻¹ᵁ h.smoothLocus := by
    rw [h1]
    trivial
  exact h2

end SmoothFibre

section FiniteSpan

private theorem scalarsToGlobalSections_eq_appTop {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) :
    scalarsToGlobalSections k sX = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop).hom :=
  rfl

/-- On a proper `κ`-scheme, the global sections of `𝒪(E)` for a Cartier divisor `E` are spanned
over `κ` by finitely many sections. -/
private theorem exists_finite_span_divisorialSubmodule {κ : Type u} [Field κ] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y] (g : Y ⟶ Spec (.of κ)) [IsProper g]
    (E : Divisor Y) (hE : E.IsCartier) :
    ∃ (m : ℕ) (e : Fin m → (rationalFunctionsPresheaf Y).obj (op ⊤)),
      (∀ i, e i ∈ E.divisorialSubmodule ⊤) ∧
      ∀ x ∈ E.divisorialSubmodule ⊤, ∃ c : Fin m → κ,
        x = ∑ i, ((Scheme.ΓSpecIso (.of κ)).inv ≫ g.appTop).hom (c i) • e i := by
  letI : Module κ (E.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ g)
  haveI : FiniteDimensional κ (E.divisorialSubmodule ⊤) :=
    MMP.Fourfold.finiteDimensional_sections g E hE
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := κ) (M := E.divisorialSubmodule ⊤)
  have hφ : scalarsToGlobalSections κ g = ((Scheme.ΓSpecIso (.of κ)).inv ≫ g.appTop).hom :=
    scalarsToGlobalSections_eq_appTop g
  refine ⟨s.card, fun i => ((s.equivFin.symm i : E.divisorialSubmodule ⊤) :
    (rationalFunctionsPresheaf Y).obj (op ⊤)),
    fun i => (s.equivFin.symm i : E.divisorialSubmodule ⊤).2, ?_⟩
  intro x hx
  have hx' : (⟨x, hx⟩ : E.divisorialSubmodule ⊤) ∈ Submodule.span κ (s : Set _) := by
    rw [hs]; trivial
  obtain ⟨f, hf⟩ := Submodule.mem_span_finset.1 hx'
  refine ⟨fun i => f (s.equivFin.symm i), ?_⟩
  have h1 := congrArg Subtype.val hf.2
  rw [Submodule.coe_sum] at h1
  replace h1 : ∑ i ∈ s, ((f i • i : E.divisorialSubmodule ⊤) :
    (rationalFunctionsPresheaf Y).obj (op ⊤)) = x := h1
  rw [← h1, ← Finset.sum_coe_sort s]
  rw [← Equiv.sum_comp s.equivFin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [← hφ]
  rfl

end FiniteSpan

section CoeffComp

private theorem isPullback_congr_hom {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f g : X ⟶ Y} (hfg : f = g) {B : Divisor Y}
    {hBf : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {hBg : ∀ Z : irreducibleComponents X, g (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback f hBf B') : B.IsPullback g hBg B' := by
  subst hfg
  exact h

variable {W V₀ Y Vη : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
  [IrreducibleSpace W] [IsLocallyNoetherian V₀] [IsNormal V₀] [CompactSpace V₀]
  [IrreducibleSpace V₀] [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Vη]
  [IsNormal Vη]

/-- Two pull-backs of one Cartier divisor along the two sides of a commutative square agree:
the coefficient at `P` of the pull-back along `p` of `N = fts^* K_Y` is the coefficient at `Q₀`
of `q^* K_Y`, whenever the stalk map of `ι₀` at the generic point of `P` is an isomorphism. -/
private theorem coeff_pullback_comp_eq (K_Y : Divisor Y) (hKY : K_Y.IsCartier)
    (q : V₀ ⟶ Y) [IsDominant q] (ι₀ : W ⟶ V₀) [IsDominant ι₀] (p : W ⟶ Vη) (fts : Vη ⟶ Y)
    (hcomm : ι₀ ≫ q = p ≫ fts) (N : Divisor Vη) (hN : N.IsCartier)
    (hgen : ∀ Z : irreducibleComponents W, p (componentGenericPoint W Z) ∉ N.supp)
    {hfts : ∀ Z : irreducibleComponents Vη, fts (componentGenericPoint Vη Z) ∉ K_Y.supp}
    (hNpb : K_Y.IsPullback fts hfts N)
    (P : MMP.Mori.PrimeDivisor W) (Q₀ : MMP.Mori.PrimeDivisor V₀)
    (hP : ι₀ P.genericPoint = Q₀.genericPoint) [IsIso (ι₀.stalkMap P.genericPoint)] :
    (K_Y.pullback (f := q) hKY
      (fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant q K_Y Z)).coeff Q₀ =
      (N.pullback (f := p) hN hgen).coeff P := by
  set hq := fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant q K_Y Z
  set B₁ := K_Y.pullback (f := q) hKY hq with hB₁def
  have hB₁ : K_Y.IsPullback q hq B₁ := Divisor.isPullback_pullback hKY hq
  have hB₁c : B₁.IsCartier := Divisor.IsPullback.isCartier hB₁ hKY
  have hι₀ : ∀ Z : irreducibleComponents W, ι₀ (componentGenericPoint W Z) ∉ B₁.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant ι₀ B₁ Z
  have hD : B₁.IsPullback ι₀ hι₀ (B₁.pullback (f := ι₀) hB₁c hι₀) :=
    Divisor.isPullback_pullback hB₁c hι₀
  have hD₂ : N.IsPullback p hgen (N.pullback (f := p) hN hgen) :=
    Divisor.isPullback_pullback hN hgen
  have hB'' : ∀ Z : irreducibleComponents W, (ι₀ ≫ q) (componentGenericPoint W Z) ∉ K_Y.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (ι₀ ≫ q) K_Y Z
  have hc1 := Divisor.IsPullback.comp hKY hB₁ hD hB''
  have hB''' : ∀ Z : irreducibleComponents W, (p ≫ fts) (componentGenericPoint W Z) ∉ K_Y.supp :=
    fun Z => by rw [← hcomm]; exact hB'' Z
  have hc2 := Divisor.IsPullback.comp hKY hNpb hD₂ hB'''
  have hc2' : K_Y.IsPullback (ι₀ ≫ q) hB'' (N.pullback (f := p) hN hgen) :=
    isPullback_congr_hom hcomm.symm hc2
  have heq := Divisor.IsPullback.eq hKY hc1 hc2'
  rw [← heq]
  exact (MMP.Positivity.coeff_eq_of_isPullback P Q₀ hP hB₁c hD).symm

end CoeffComp

section RestrictPullback

/-- The coefficient of the restriction `f^♮ D` at `Q` is the coefficient of `D` at any prime
divisor `P` whose generic point is the image of the generic point of `Q`. -/
private theorem coeff_restrictAlong_eq {R : Type*} [Zero R] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f]
    (D : DivisorWithCoeffs R Y) {Q : MMP.Mori.PrimeDivisor X} {P : MMP.Mori.PrimeDivisor Y}
    (hP : P.genericPoint = f Q.genericPoint) :
    (DivisorWithCoeffs.restrictAlong f D).coeff Q = D.coeff P := by
  have h : Order.coheight (f Q.genericPoint) = 1 := by
    rw [← hP]; exact AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  have hPe : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h = P := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    rw [AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
    exact hP.symm
  unfold DivisorWithCoeffs.restrictAlong
  simp only [DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]
  rw [dif_pos h, hPe]

/-- The restriction `K|_{V_η}` of a divisor to the generic fibre is the pull-back of the
restriction `K|_Y` to an open `Y ⊇ V_η` along the induced morphism `V_η ⟶ Y`. -/
private theorem restrictAlong_isPullback {T V : Scheme.{u}} [IsIntegral T] [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] (π : V ⟶ T) [IsDominant π]
    [IsIntegral (π.fiber (genericPoint T))] [IsLocallyNoetherian (π.fiber (genericPoint T))]
    [IsNormal (π.fiber (genericPoint T))]
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint T))]
    [IsDominant (π.fiberι (genericPoint T))]
    (Y : V.Opens) [IsLocallyNoetherian Y.toScheme] [IsNormal Y.toScheme] (K : Divisor V)
    (hKY : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen Y K))
    (fts : π.fiber (genericPoint T) ⟶ Y.toScheme)
    (hfts_comp : fts ≫ Y.ι = π.fiberι (genericPoint T))
    {hfts : ∀ Z : irreducibleComponents (π.fiber (genericPoint T)),
      fts (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen Y K)} :
    Divisor.IsPullback fts (DivisorWithCoeffs.restrictOpen Y K) hfts
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint T)) K) := by
  haveI : CompactSpace (π.fiber (genericPoint T)) := inferInstance
  have hι := GenFibre.refl π
  have hst : ∀ x, IsIso (fts.stalkMap x) := by
    intro x
    have h1 : IsIso ((fts ≫ Y.ι).stalkMap x) := by
      rw [hfts_comp]; exact isIso_stalkMap_fiberι_genericPoint' π x
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap Y.ι _) h1
  have hpb := Divisor.isPullback_pullback hKY hfts
  convert hpb using 1
  ext E
  haveI := hst E.genericPoint
  have hc : Order.coheight (fts E.genericPoint) = 1 := by
    rw [← coheight_eq_of_isOpenImmersion Y.ι, ← Scheme.Hom.comp_apply, hfts_comp,
      coheight_fiberι_genericPoint]
    exact E.coheight_genericPoint
  set E' := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (fts E.genericPoint) hc
  have hE' : Mori.PrimeDivisor.genericPoint E' = fts E.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  rw [MMP.Positivity.coeff_eq_of_isPullback E E' hE'.symm hKY hpb,
    DivisorWithCoeffs.coeff_restrictOpen,
    coeff_restrictAlong_eq (π.fiberι (genericPoint T)) K
      (Q := E) (P := hι.pd E) (hι.genericPoint_pd E)]
  congr 1
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
  have e3 : Y.ι (Mori.PrimeDivisor.genericPoint E') =
      π.fiberι (genericPoint T) E.genericPoint := by
    rw [hE', ← Scheme.Hom.comp_apply, hfts_comp]
  exact (hι.genericPoint_pd E).trans e3.symm

end RestrictPullback

section FibrePowerCoeff

/-- The open subscheme `V^{(s)}_∘` of the fibre power. -/
private noncomputable abbrev smoothPow {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] (s : ℕ) :
    (widePullback T (fun _ : Fin s => V) (fun _ => h)).Opens :=
  ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus

/-- The restriction `p_i|_{V^{(s)}_∘} : V^{(s)}_∘ ⟶ V^sm`. -/
private noncomputable abbrev smoothProj {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] {s : ℕ} (i : Fin s) :
    (smoothPow h s).toScheme ⟶ h.smoothLocus.toScheme :=
  (WidePullback.π (fun _ : Fin s => h) i).resLE h.smoothLocus (smoothPow h s) (iInf_le _ i)

private theorem coeff_fibrePowerPullback {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] {s : ℕ} (i : Fin s) (E : QDivisor V)
    [IsLocallyNoetherian (smoothPow h s).toScheme] [IsNormal (smoothPow h s).toScheme]
    [CompactSpace (smoothPow h s).toScheme] [IsLocallyNoetherian h.smoothLocus.toScheme]
    [IsNormal h.smoothLocus.toScheme]
    (hQ : QDivisor.IsQCartier (DivisorWithCoeffs.restrictOpen h.smoothLocus E))
    (hsupp : ∀ Z : irreducibleComponents (smoothPow h s).toScheme,
      smoothProj h i (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen h.smoothLocus E))
    (Q₀ : MMP.Mori.PrimeDivisor (smoothPow h s).toScheme) :
    (fibrePowerPullback h i E).coeff (OpenWeilRestriction.primeDivisorMap (smoothPow h s).ι Q₀) =
      (QDivisor.pullback (f := smoothProj h i) (DivisorWithCoeffs.restrictOpen h.smoothLocus E)
        hQ hsupp).coeff Q₀ := by
  have hc : IsLocallyNoetherian (smoothPow h s).toScheme ∧ IsNormal (smoothPow h s).toScheme ∧
      CompactSpace (smoothPow h s).toScheme ∧ IsLocallyNoetherian h.smoothLocus.toScheme ∧
      IsNormal h.smoothLocus.toScheme := ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩
  unfold fibrePowerPullback
  simp only [dif_pos hc, dif_pos (And.intro hQ hsupp)]
  exact Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
    (OpenWeilRestriction.primeDivisorMap_injective (smoothPow h s).ι).injOn (Set.mem_univ _)

private theorem smooth_smoothLocus_ι_comp {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] : Smooth (h.smoothLocus.ι ≫ h) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  exact Scheme.Opens.ι_preimage_self _

/-- The section `V ⟶ V^{(s)}` of `p_i`, for `i : Fin s`. -/
private noncomputable def powSection {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) :
    V ⟶ widePullback T (fun _ : Fin s => V) (fun _ => h) :=
  WidePullback.lift h (fun _ => 𝟙 V) (fun _ => Category.id_comp h)

private theorem powSection_π {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) (i : Fin s) :
    powSection h s ≫ WidePullback.π (fun _ : Fin s => h) i = 𝟙 V := by
  simp [powSection]

private theorem isDominant_π {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) (i : Fin s) :
    IsDominant (WidePullback.π (fun _ : Fin s => h) i) := by
  haveI : Surjective (WidePullback.π (fun _ : Fin s => h) i) := ⟨fun y => ⟨(powSection h s) y, by
    rw [← Scheme.Hom.comp_apply, powSection_π]; rfl⟩⟩
  exact ⟨(Scheme.Hom.surjective _).denseRange⟩

/-- The `s`-th power `V_y^s` of the fibre over `y`. -/
private noncomputable abbrev FibPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) : Scheme.{u} :=
  widePullback (Spec (T.residueField y)) (fun _ : Fin s => h.fiber y)
    (fun _ => h.fiberToSpecResidueField y)

/-- The `s`-th fibre power of `h`. -/
private noncomputable abbrev FibPowZ {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) : Scheme.{u} :=
  widePullback T (fun _ : Fin s => V) (fun _ => h)

/-- The points of the `s`-th power of the fibre lie in `V^{(s)}_∘` when the fibre lies in the
smooth locus. -/
private theorem fibιPow_mem_smoothPow {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] (y : T) (s : ℕ)
    (hSm : ∀ z : h.fiber y, h.fiberι y z ∈ h.smoothLocus) (x : FibPow h y s) :
    fibιPow h y s x ∈ smoothPow h s := by
  show fibιPow h y s x ∈ ((⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus :
    (FibPowZ h s).Opens) : Set (FibPowZ h s))
  rw [TopologicalSpace.Opens.coe_iInf]
  refine Set.mem_iInter.2 fun j => ?_
  show WidePullback.π (fun _ : Fin s => h) j (fibιPow h y s x) ∈ h.smoothLocus
  rw [← Scheme.Hom.comp_apply, fibιPow_π, Scheme.Hom.comp_apply]
  exact hSm _

/-- The coefficient of `∑ᵢ (K_{V/T})^{[i]}` at the prime divisor of `V^{(s)}` corresponding to a
prime divisor `P` of `V_η^s` is the coefficient of `p_i^* N_η` at `P`. -/
private theorem coeff_fibrePowerPullback_eq {T V : Scheme.{u}} [IsIntegral T] [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] (h : V ⟶ T) [LocallyOfFinitePresentation h]
    [IsDominant h] [IsIntegral (h.fiber (genericPoint T))]
    [IsLocallyNoetherian (h.fiber (genericPoint T))] [IsNormal (h.fiber (genericPoint T))]
    [TopologicalSpace.NoetherianSpace (h.fiber (genericPoint T))]
    [IsDominant (h.fiberι (genericPoint T))]
    {s : ℕ} (i : Fin s) [IsIntegral (FibPowZ h s)] [IsLocallyNoetherian (FibPowZ h s)]
    [IsNormal (FibPowZ h s)] [CompactSpace (FibPowZ h s)]
    [IsLocallyNoetherian (FibPow h (genericPoint T) s)] [IsNormal (FibPow h (genericPoint T) s)]
    [CompactSpace (FibPow h (genericPoint T) s)]
    (K : Divisor V)
    (hKsm : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen h.smoothLocus K))
    (hSm : ∀ z : h.fiber (genericPoint T), h.fiberι (genericPoint T) z ∈ h.smoothLocus)
    (hN : Divisor.IsCartier (DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K))
    (hgen : ∀ Z : irreducibleComponents (FibPow h (genericPoint T) s),
      WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i
        (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K))
    (P : MMP.Mori.PrimeDivisor (FibPow h (genericPoint T) s)) :
    (fibrePowerPullback h i (Divisor.toQDivisor K)).coeff
        ((GenFibre.of_isPullback (isPullback_fibιPow h (genericPoint T) s)).pd P) =
      ((Divisor.pullback (f := WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField
        (genericPoint T)) i)
        (DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K) hN hgen).coeff P : ℚ) := by
  have hπ := isDominant_π h s i
  haveI : IsDominant (WidePullback.base (fun _ : Fin s => h)) := by
    have : WidePullback.base (fun _ : Fin s => h) =
        WidePullback.π (fun _ : Fin s => h) i ≫ h := (WidePullback.π_arrow _ i).symm
    rw [this]; infer_instance
  have hι := GenFibre.of_isPullback (isPullback_fibιPow h (genericPoint T) s)
  haveI : IsIntegral (FibPow h (genericPoint T) s) := hι.isIntegral
  haveI : IsDominant (fibιPow h (genericPoint T) s) := hι.isDominant
  have hrange : ∀ x, fibιPow h (genericPoint T) s x ∈ smoothPow h s :=
    fun x => fibιPow_mem_smoothPow h (genericPoint T) s hSm x
  haveI : Nonempty (smoothPow h s) :=
    ⟨⟨fibιPow h (genericPoint T) s (Classical.arbitrary _), hrange _⟩⟩
  haveI : IsIntegral (smoothPow h s).toScheme := isIntegral_of_isOpenImmersion (smoothPow h s).ι
  haveI : CompactSpace (smoothPow h s).toScheme := by
    haveI : IsNoetherian (FibPowZ h s) := {}
    exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  let ι₀ : FibPow h (genericPoint T) s ⟶ (smoothPow h s).toScheme :=
    IsOpenImmersion.lift (smoothPow h s).ι (fibιPow h (genericPoint T) s) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hrange x)
  have hι₀ : ι₀ ≫ (smoothPow h s).ι = fibιPow h (genericPoint T) s :=
    IsOpenImmersion.lift_fac _ _ _
  haveI : IsDominant ι₀ := by
    haveI : IsDominant (ι₀ ≫ (smoothPow h s).ι) := by rw [hι₀]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion ι₀ (smoothPow h s).ι
  haveI : Nonempty h.smoothLocus := ⟨⟨h.fiberι (genericPoint T) (Classical.arbitrary _), hSm _⟩⟩
  haveI : IsIntegral h.smoothLocus.toScheme := isIntegral_of_isOpenImmersion h.smoothLocus.ι
  let fts : h.fiber (genericPoint T) ⟶ h.smoothLocus.toScheme :=
    IsOpenImmersion.lift h.smoothLocus.ι (h.fiberι (genericPoint T)) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hSm x)
  have hfts : fts ≫ h.smoothLocus.ι = h.fiberι (genericPoint T) :=
    IsOpenImmersion.lift_fac _ _ _
  haveI : IsDominant fts := by
    haveI : IsDominant (fts ≫ h.smoothLocus.ι) := by rw [hfts]; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion fts h.smoothLocus.ι
  have hq1 : smoothProj h i ≫ h.smoothLocus.ι = (smoothPow h s).ι ≫
      WidePullback.π (fun _ : Fin s => h) i := Scheme.Hom.resLE_comp_ι _ _
  haveI : IsDominant (smoothProj h i) := by
    haveI : IsDominant (smoothProj h i ≫ h.smoothLocus.ι) := by
      rw [hq1]
      haveI : IsDominant (smoothPow h s).ι :=
        Opens.isDominant_ι ((smoothPow h s).isOpen.dense ⟨_, hrange (Classical.arbitrary _)⟩)
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion _ h.smoothLocus.ι
  have hcomm : ι₀ ≫ smoothProj h i =
      WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i ≫ fts := by
    rw [← cancel_mono h.smoothLocus.ι, Category.assoc, Category.assoc, hq1, hfts,
      ← Category.assoc, hι₀, fibιPow_π]
  have hstalk : ∀ x, IsIso (ι₀.stalkMap x) := by
    intro x
    have h1 : IsIso ((ι₀ ≫ (smoothPow h s).ι).stalkMap x) := by
      rw [hι₀]; exact hι.isIso_stalkMap x
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap (smoothPow h s).ι _) h1
  have hQ0 : Order.coheight (ι₀ P.genericPoint) = 1 := by
    rw [← coheight_eq_of_isOpenImmersion (smoothPow h s).ι, ← Scheme.Hom.comp_apply, hι₀,
      hι.coheight_eq]
    exact P.coheight_genericPoint
  set Q₀ := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (ι₀ P.genericPoint) hQ0 with hQ₀
  have hQ₀gp : Mori.PrimeDivisor.genericPoint Q₀ = ι₀ P.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  have hpd : OpenWeilRestriction.primeDivisorMap (smoothPow h s).ι Q₀ = hι.pd P := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    have e1 : (smoothPow h s).ι (Mori.PrimeDivisor.genericPoint Q₀) =
        fibιPow h (genericPoint T) s P.genericPoint := by
      rw [hQ₀gp, ← Scheme.Hom.comp_apply, hι₀]
    exact e1.trans (hι.genericPoint_pd P).symm
  rw [← hpd]
  have hKQ : DivisorWithCoeffs.restrictOpen h.smoothLocus (Divisor.toQDivisor K) =
      Divisor.toQDivisor (DivisorWithCoeffs.restrictOpen h.smoothLocus K) := by
    ext Q
    rfl
  have hQc : QDivisor.IsQCartier
      (DivisorWithCoeffs.restrictOpen h.smoothLocus (Divisor.toQDivisor K)) := by
    rw [hKQ]; exact QDivisor.isQCartier_toQDivisor hKsm
  have hsupp : ∀ Z : irreducibleComponents (smoothPow h s).toScheme,
      smoothProj h i (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen h.smoothLocus (Divisor.toQDivisor K)) := by
    intro Z
    rw [hKQ, Divisor.supp_toQDivisor]
    exact MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (smoothProj h i) _ Z
  rw [coeff_fibrePowerPullback h i (Divisor.toQDivisor K) hQc hsupp Q₀]
  have hq : ∀ Z : irreducibleComponents (smoothPow h s).toScheme,
      smoothProj h i (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen h.smoothLocus K) :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (smoothProj h i) _ Z
  have key : ∀ (D : QDivisor h.smoothLocus.toScheme)
      (hD : D = Divisor.toQDivisor (DivisorWithCoeffs.restrictOpen h.smoothLocus K))
      (hQ' : QDivisor.IsQCartier D)
      (hs' : ∀ Z : irreducibleComponents (smoothPow h s).toScheme,
        smoothProj h i (componentGenericPoint _ Z) ∉ DivisorWithCoeffs.supp D),
      (QDivisor.pullback (f := smoothProj h i) D hQ' hs').coeff Q₀ =
        ((Divisor.pullback (f := smoothProj h i)
          (DivisorWithCoeffs.restrictOpen h.smoothLocus K) hKsm hq).coeff Q₀ : ℚ) := by
    rintro D rfl hQ' hs'
    rw [QDivisor.IsPullback.pullback_eq hQ'
      (QDivisor.isPullback_toQDivisor hKsm hs' (Divisor.isPullback_pullback hKsm hq))]
    rfl
  rw [key _ hKQ hQc hsupp]
  haveI := hstalk P.genericPoint
  have hNpb := restrictAlong_isPullback h h.smoothLocus K hKsm fts hfts
    (hfts := fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant fts _ Z)
  congr 1
  exact coeff_pullback_comp_eq (DivisorWithCoeffs.restrictOpen h.smoothLocus K) hKsm
    (smoothProj h i) ι₀
    (WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) fts
    hcomm _ hN hgen hNpb P Q₀ hQ₀gp.symm

private theorem isDominant_base {T V : Scheme.{u}} (h : V ⟶ T) [IsDominant h] (s : ℕ) :
    IsDominant (WidePullback.base (fun _ : Fin s => h)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · haveI : IsIso (WidePullback.base (fun _ : Fin 0 => h)) :=
      ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
        refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
        simp, by simp⟩⟩
    infer_instance
  · have hπ := isDominant_π h s ⟨0, hs⟩
    have : WidePullback.base (fun _ : Fin s => h) =
        WidePullback.π (fun _ : Fin s => h) ⟨0, hs⟩ ≫ h := (WidePullback.π_arrow _ _).symm
    rw [this]
    infer_instance

private theorem genericPoint_notMem_supp {T : Scheme.{u}} [IsIntegral T] (D : Divisor T) :
    genericPoint T ∉ DivisorWithCoeffs.supp D := by
  have h := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 T) D
    (pointComponent (genericPoint T))
  rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint] at h
  exact h

end FibrePowerCoeff

/-- A divisor on the generic fibre whose coefficients are those of `K` at the prime divisors with
the same generic point is the restriction of `K`. -/
private theorem eq_restrictAlong_of_coeff {T V : Scheme.{u}} [IsIntegral T] [IsIntegral V]
    (h : V ⟶ T) [IsIntegral (h.fiber (genericPoint T))]
    [TopologicalSpace.NoetherianSpace (h.fiber (genericPoint T))]
    [IsDominant (h.fiberι (genericPoint T))]
    (K : Divisor V) (N : Divisor (h.fiber (genericPoint T)))
    (hN : ∀ (Q : Mori.PrimeDivisor (h.fiber (genericPoint T))) (P : Mori.PrimeDivisor V),
      h.fiberι (genericPoint T) Q.genericPoint = P.genericPoint → N.coeff Q = K.coeff P) :
    N = DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K := by
  have hrefl := GenFibre.refl h
  ext Q
  have h1 := hN Q (hrefl.pd Q) (hrefl.genericPoint_pd Q).symm
  have h2 := coeff_restrictAlong_eq (h.fiberι (genericPoint T)) K
    (Q := Q) (P := hrefl.pd Q) (hrefl.genericPoint_pd Q)
  exact h1.trans h2.symm

/-- **Horizontal effectivity on a fibre power is a condition on the generic fibre.** Let
`(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model over an algebraically closed field of
characteristic zero of `f : X ⟶ Y` (with `f.app U` an isomorphism for every open `U`, `(b, φ)`
normalized and `b ≥ 1`), `η` the generic point of `T`, `κ = κ(η)`, `V_η` the generic fibre of `h`,
`N_η` the restriction of `K_{V/T}` to `V_η` (any divisor on `V_η` whose coefficient at a prime
divisor `Q` is that of `K_{V/T}` at the prime divisor of `V` with the same generic point), and
`V_η^s = V_η ×_κ ⋯ ×_κ V_η` with projections `p_i` and morphism `ι : V_η^s ⟶ V^{(s)}`. Then
`V_η` is geometrically integral, smooth and proper over `κ`, with function field `k(V)`; `N_η` is
Cartier; `H = H⁰(V_η, 𝒪(N_η))` is finite-dimensional over `κ`, and a unit `u` of `k(V)`
satisfies `ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every prime divisor `Q` horizontal over `T` iff
`u ∈ H`. Moreover `V_η^s` is the generic fibre of `h^{(s)}` through `ι`, lies in `V^{(s)}_∘`, is
integral with function field `k(V^{(s)})`, the space `H^{(s)} = H⁰(V_η^s, 𝒪(∑ᵢ pᵢ^* N_η))` is
finite-dimensional over `κ`, and a unit `u` of `k(V^{(s)})` satisfies
`ord_Q(u) + coeff_Q(K^{(s)}) ≥ 0` for every prime divisor `Q` of `V^{(s)}` horizontal over `T`
iff `u ∈ H^{(s)}`. -/
@[mmp "lem_msp_power_rank_one_generic_fibre"]
public theorem IsSemistableRootModel.horizontal_nonneg_iff_mem_divisorialSubmodule_genericFibre
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hp : p = ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)
    (hωT : (divisorOfForm ωT).IsCartier)
    [IsIntegral (h.fiber (genericPoint T))] [IsLocallyNoetherian (h.fiber (genericPoint T))]
    [IsNormal (h.fiber (genericPoint T))] [CompactSpace (h.fiber (genericPoint T))]
    [IsDominant (h.fiberι (genericPoint T))]
    (s : ℕ)
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback (Spec (T.residueField (genericPoint T)))
      (fun _ : Fin s => h.fiber (genericPoint T))
      (fun _ => h.fiberToSpecResidueField (genericPoint T)))]
    [IsNormal (widePullback (Spec (T.residueField (genericPoint T)))
      (fun _ : Fin s => h.fiber (genericPoint T))
      (fun _ => h.fiberToSpecResidueField (genericPoint T)))]
    [CompactSpace (widePullback (Spec (T.residueField (genericPoint T)))
      (fun _ : Fin s => h.fiber (genericPoint T))
      (fun _ => h.fiberToSpecResidueField (genericPoint T)) : Scheme.{u})] :
    let K : Divisor V := relativeCanonicalDivisor sX Ω ωT hωT p h
    ∀ N : Divisor (h.fiber (genericPoint T)),
    (∀ (Q : Mori.PrimeDivisor (h.fiber (genericPoint T))) (P : Mori.PrimeDivisor V),
      h.fiberι (genericPoint T) Q.genericPoint = P.genericPoint → N.coeff Q = K.coeff P) →
    let ι : widePullback (Spec (T.residueField (genericPoint T)))
        (fun _ : Fin s => h.fiber (genericPoint T))
        (fun _ => h.fiberToSpecResidueField (genericPoint T)) ⟶
        widePullback T (fun _ : Fin s => V) (fun _ => h) :=
      WidePullback.lift
        (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) ≫
          T.fromSpecResidueField (genericPoint T))
        (fun i => WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i ≫
          h.fiberι (genericPoint T))
        (fun i => by
          have hc : h.fiberι (genericPoint T) ≫ h =
              h.fiberToSpecResidueField (genericPoint T) ≫ T.fromSpecResidueField (genericPoint T) :=
            pullback.condition
          rw [Category.assoc, hc, ← Category.assoc, WidePullback.π_arrow])
    GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)) ∧
      Smooth (h.fiberToSpecResidueField (genericPoint T)) ∧
      IsProper (h.fiberToSpecResidueField (genericPoint T)) ∧
      Function.Bijective (functionFieldMap (h.fiberι (genericPoint T))) ∧
      ∃ hN : N.IsCartier,
        (∃ (m : ℕ) (e : Fin m →
            (rationalFunctionsPresheaf (h.fiber (genericPoint T))).obj (op ⊤)),
          (∀ i, e i ∈ N.divisorialSubmodule ⊤) ∧
          ∀ x ∈ N.divisorialSubmodule ⊤, ∃ c : Fin m → T.residueField (genericPoint T),
            x = ∑ i, ((Scheme.ΓSpecIso (T.residueField (genericPoint T))).inv ≫
              (h.fiberToSpecResidueField (genericPoint T)).appTop).hom (c i) • e i) ∧
        (∀ u : (RationalFunctions V)ˣ,
          (∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h → 0 ≤ Q.ord u + K.coeff Q) ↔
            (rationalFunctionsPresheafTopEquiv (h.fiber (genericPoint T))).symm
                ((rationalFunctionsEquivFunctionField (h.fiber (genericPoint T))).symm
                  (functionFieldMap (h.fiberι (genericPoint T))
                    (rationalFunctionsEquivFunctionField V (u : RationalFunctions V)))) ∈
              N.divisorialSubmodule ⊤) ∧
        IsPullback ι (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)))
          (WidePullback.base (fun _ : Fin s => h)) (T.fromSpecResidueField (genericPoint T)) ∧
        (∀ x, ι x ∈ ⨅ i, WidePullback.π (fun _ : Fin s => h) i ⁻¹ᵁ h.smoothLocus) ∧
        ∃ (_ : IsIntegral (widePullback (Spec (T.residueField (genericPoint T)))
            (fun _ : Fin s => h.fiber (genericPoint T))
            (fun _ => h.fiberToSpecResidueField (genericPoint T)))) (_ : IsDominant ι),
          Function.Bijective (functionFieldMap ι) ∧
          ∃ hgen : ∀ (i : Fin s) (Z : irreducibleComponents (widePullback
              (Spec (T.residueField (genericPoint T))) (fun _ : Fin s => h.fiber (genericPoint T))
              (fun _ => h.fiberToSpecResidueField (genericPoint T)) : Scheme.{u})),
              WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i
                (componentGenericPoint _ Z) ∉ DivisorWithCoeffs.supp N,
            (∃ (m : ℕ) (e : Fin m → (rationalFunctionsPresheaf (widePullback
                (Spec (T.residueField (genericPoint T))) (fun _ : Fin s => h.fiber (genericPoint T))
                (fun _ => h.fiberToSpecResidueField (genericPoint T)))).obj (op ⊤)),
              (∀ j, e j ∈ (∑ i, N.pullback (f := WidePullback.π
                (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
                  (hgen i)).divisorialSubmodule ⊤) ∧
              ∀ x ∈ (∑ i, N.pullback (f := WidePullback.π
                  (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
                    (hgen i)).divisorialSubmodule ⊤,
                ∃ c : Fin m → T.residueField (genericPoint T),
                  x = ∑ j, ((Scheme.ΓSpecIso (T.residueField (genericPoint T))).inv ≫
                    (WidePullback.base (fun _ : Fin s =>
                      h.fiberToSpecResidueField (genericPoint T))).appTop).hom (c j) • e j) ∧
            ∀ u : (RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h)))ˣ,
              (∀ Q : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
                Q.IsHorizontal (WidePullback.base (fun _ : Fin s => h)) →
                  0 ≤ (Q.ord u : ℚ) +
                    (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff Q) ↔
                (rationalFunctionsPresheafTopEquiv _).symm
                    ((rationalFunctionsEquivFunctionField _).symm
                      (functionFieldMap ι (rationalFunctionsEquivFunctionField _
                        (u : RationalFunctions _)))) ∈
                  (∑ i, N.pullback (f := WidePullback.π
                    (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
                      (hgen i)).divisorialSubmodule ⊤ := by
  intro K N hNc ι
  haveI : IsNoetherian (h.fiber (genericPoint T)) := {}
  haveI : TopologicalSpace.NoetherianSpace (h.fiber (genericPoint T)) := inferInstance
  have hNe : N = DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K :=
    eq_restrictAlong_of_coeff h K N hNc
  subst hNe
  set N : Divisor (h.fiber (genericPoint T)) :=
    DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) K with hNdef
  clear hNc
  have hTproj : AlgebraicGeometry.IsProjectiveVariety k sT := hM.isProjectiveVariety_T
  haveI : IsSeparated sT := hTproj.toIsVariety.toIsSeparated
  have hVproj : AlgebraicGeometry.IsProjectiveVariety k (h ≫ sT) := hM.isProjectiveVariety_V
  haveI : IsProper (h ≫ sT) :=
    ((isProjectiveVariety_iff_isProjective' k _).mp hVproj).2.isProper
  haveI hhP : IsProper h := IsProper.of_comp h sT
  have hws := hM.isWeaklySemistableWithReducedFibres
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : k[X])).map
      (algebraMap k X.functionField)
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  have hGI := hM.geometricallyIntegral_fiberToSpecResidueField hf hφ hb hsplit
  haveI hsmU : Smooth (h ∣_ SigmaT.supp.compl) := hws.smooth_morphismRestrict
  have hηU : genericPoint T ∈ (SigmaT.supp.compl : T.Opens) := genericPoint_notMem_supp SigmaT
  have hSmooth : Smooth (h.fiberToSpecResidueField (genericPoint T)) :=
    smooth_fiberToSpecResidueField_of_smooth h _ _ hηU
  have hSm : ∀ z : h.fiber (genericPoint T), h.fiberι (genericPoint T) z ∈ h.smoothLocus :=
    fiberι_mem_smoothLocus_of_smooth h _ _ hηU
  haveI hProper : IsProper (h.fiberToSpecResidueField (genericPoint T)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (isPullback_fiber h (genericPoint T)) hhP
  have hZproj : AlgebraicGeometry.IsProjectiveVariety k
      (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    (hM.isNormalVariety_and_isProjectiveVariety_widePullback hf hφ hb s).2
  haveI hZP : IsProper (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    ((isProjectiveVariety_iff_isProjective' k _).mp hZproj).2.isProper
  haveI hZbP : IsProper (WidePullback.base (fun _ : Fin s => h)) := IsProper.of_comp _ sT
  haveI : CompactSpace (FibPowZ h s) :=
    QuasiCompact.compactSpace_of_compactSpace (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI : IsDominant (WidePullback.base (fun _ : Fin s => h)) := isDominant_base h s
  have hι : GenFibre (WidePullback.base (fun _ : Fin s => h)) ι :=
    GenFibre.of_isPullback (isPullback_fibιPow h (genericPoint T) s)
  haveI hWint : IsIntegral (FibPow h (genericPoint T) s) := hι.isIntegral
  haveI hιdom : IsDominant ι := hι.isDominant
  haveI : LocallyOfFinitePresentation (h.fiberToSpecResidueField (genericPoint T)) :=
    inferInstance
  have hsmScheme : MMP.Mori.IsSmoothScheme (h.fiberToSpecResidueField (genericPoint T)) :=
    (MMP.Mori.isSmoothScheme_iff _).mpr hSmooth
  have hN : N.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hsmScheme N
  haveI : LocallyOfFinitePresentation sT :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sT := (MMP.Mori.isSmoothScheme_iff sT).mp hM.isSmoothScheme_T
  haveI : Smooth (h.smoothLocus.ι ≫ h ≫ sT) := by
    rw [← Category.assoc]
    haveI := smooth_smoothLocus_ι_comp h
    infer_instance
  have hsmV : MMP.Mori.IsSmoothScheme (h.smoothLocus.ι ≫ h ≫ sT) :=
    (MMP.Mori.isSmoothScheme_iff (h.smoothLocus.ι ≫ h ≫ sT)).mpr inferInstance
  have hKsm : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen h.smoothLocus K) :=
    MMP.Fourfold.isCartier_of_isSmoothScheme hsmV _
  have hgen : ∀ (i : Fin s) (Z : irreducibleComponents (FibPow h (genericPoint T) s)),
      WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i
        (componentGenericPoint _ Z) ∉ DivisorWithCoeffs.supp N := by
    intro i Z
    haveI := isDominant_π (h.fiberToSpecResidueField (genericPoint T)) s i
    exact MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ N Z
  have hrefl := GenFibre.refl h
  have hFF : Function.Bijective (functionFieldMap (h.fiberι (genericPoint T))) := by
    haveI := hrefl.isIso_stalkMap (genericPoint (h.fiber (genericPoint T)))
    exact bijective_functionFieldMap_of_isIso _
  have hFF2 : Function.Bijective (functionFieldMap ι) := by
    haveI := hι.isIso_stalkMap (genericPoint (FibPow h (genericPoint T) s))
    exact bijective_functionFieldMap_of_isIso _
  have hfin : ∃ (m : ℕ) (e : Fin m →
        (rationalFunctionsPresheaf (h.fiber (genericPoint T))).obj (op ⊤)),
      (∀ i, e i ∈ N.divisorialSubmodule ⊤) ∧
      ∀ x ∈ N.divisorialSubmodule ⊤, ∃ c : Fin m → T.residueField (genericPoint T),
        x = ∑ i, ((Scheme.ΓSpecIso (T.residueField (genericPoint T))).inv ≫
          (h.fiberToSpecResidueField (genericPoint T)).appTop).hom (c i) • e i :=
    @exists_finite_span_divisorialSubmodule (T.residueField (genericPoint T)) _
      (h.fiber (genericPoint T)) _ _ _ (h.fiberToSpecResidueField (genericPoint T)) hProper N hN
  have hhor : ∀ u : (RationalFunctions V)ˣ,
      (∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h → 0 ≤ Q.ord u + K.coeff Q) ↔
        (rationalFunctionsPresheafTopEquiv (h.fiber (genericPoint T))).symm
            ((rationalFunctionsEquivFunctionField (h.fiber (genericPoint T))).symm
              (functionFieldMap (h.fiberι (genericPoint T))
                (rationalFunctionsEquivFunctionField V (u : RationalFunctions V)))) ∈
          N.divisorialSubmodule ⊤ := by
    intro u
    haveI : IsDominant (h.fiberι (genericPoint T)) := inferInstance
    have := hrefl.dict (Divisor.toQDivisor K) N (fun P => by
      have := coeff_restrictAlong_eq
        (h.fiberι (genericPoint T)) K (Q := P) (P := hrefl.pd P) (hrefl.genericPoint_pd P)
      show ((K.coeff (hrefl.pd P) : ℤ) : ℚ) = ((N.coeff P : ℤ) : ℚ)
      exact congrArg _ this.symm) u
    rw [← this]
    refine forall₂_congr fun Q _ => ?_
    have h1 : (Divisor.toQDivisor K).coeff Q = (K.coeff Q : ℚ) := rfl
    rw [h1]
    exact_mod_cast Iff.rfl
  have hE : Divisor.IsCartier (∑ i : Fin s, Divisor.pullback (f := WidePullback.π
      (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) N hN (hgen i)) := by
    refine Finset.sum_induction _ (fun D => Divisor.IsCartier D) (fun a b ha hb => ha.add hb)
      Divisor.isCartier_zero ?_
    intro i _
    exact Divisor.IsPullback.isCartier (Divisor.isPullback_pullback hN (hgen i)) hN
  haveI hWbP : IsProper (WidePullback.base
      (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (isPullback_fibιPow h (genericPoint T) s) hZbP
  have hfin2 : ∃ (m : ℕ) (e : Fin m → (rationalFunctionsPresheaf (widePullback
        (Spec (T.residueField (genericPoint T))) (fun _ : Fin s => h.fiber (genericPoint T))
        (fun _ => h.fiberToSpecResidueField (genericPoint T)))).obj (op ⊤)),
      (∀ j, e j ∈ (∑ i, N.pullback (f := WidePullback.π
        (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
          (hgen i)).divisorialSubmodule ⊤) ∧
      ∀ x ∈ (∑ i, N.pullback (f := WidePullback.π
          (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
            (hgen i)).divisorialSubmodule ⊤,
        ∃ c : Fin m → T.residueField (genericPoint T),
          x = ∑ j, ((Scheme.ΓSpecIso (T.residueField (genericPoint T))).inv ≫
            (WidePullback.base (fun _ : Fin s =>
              h.fiberToSpecResidueField (genericPoint T))).appTop).hom (c j) • e j :=
    @exists_finite_span_divisorialSubmodule (T.residueField (genericPoint T)) _
      (FibPow h (genericPoint T) s) _ _ _
      (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T))) hWbP _ hE
  have hc : ∀ P : MMP.Mori.PrimeDivisor (FibPow h (genericPoint T) s),
      (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff (hι.pd P) =
        ((∑ i : Fin s, Divisor.pullback (f := WidePullback.π
          (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) N hN (hgen i)).coeff P :
          ℚ) := by
    intro P
    have e1 : (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff (hι.pd P) =
        ∑ i : Fin s, (fibrePowerPullback h i (Divisor.toQDivisor K)).coeff (hι.pd P) := by
      unfold fibrePowerRelativeCanonicalDivisor
      simp [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply]
      rfl
    have e2 : ((∑ i : Fin s, Divisor.pullback (f := WidePullback.π
          (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) N hN (hgen i)).coeff P :
          ℚ) = ∑ i : Fin s, ((Divisor.pullback (f := WidePullback.π
          (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) N hN (hgen i)).coeff P :
          ℚ) := by
      simp [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply]
    rw [e1, e2]
    exact Finset.sum_congr rfl fun i _ => coeff_fibrePowerPullback_eq h i K hKsm hSm hN (hgen i) P
  have hhor2 : ∀ u : (RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h)))ˣ,
      (∀ Q : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        Q.IsHorizontal (WidePullback.base (fun _ : Fin s => h)) →
          0 ≤ (Q.ord u : ℚ) +
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff Q) ↔
        (rationalFunctionsPresheafTopEquiv _).symm
            ((rationalFunctionsEquivFunctionField _).symm
              (functionFieldMap ι (rationalFunctionsEquivFunctionField _
                (u : RationalFunctions _)))) ∈
          (∑ i, N.pullback (f := WidePullback.π
            (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) hN
              (hgen i)).divisorialSubmodule ⊤ :=
    fun u => hι.dict (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s) _ hc u
  exact ⟨hGI, hSmooth, hProper, hFF, hN, hfin, hhor, isPullback_fibιPow h (genericPoint T) s,
    fun x => fibιPow_mem_smoothPow h (genericPoint T) s hSm x, hWint, hιdom, hFF2, hgen, hfin2,
    hhor2⟩

end MMP.Flips

end
