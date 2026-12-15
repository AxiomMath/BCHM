module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EigensheafRankOne
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EigensheafStalk
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Stalk
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.HorizontalEffectivityGenericFibre
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.SectionEigenspaces
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.NormalProjective
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalInvariance
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Morphisms.NoetherianFibres

/-!
# The eigensheaves of fibre powers have rank one

Let `f : (X, B) → Y` be a klt-trivial fibration (`IsKltTrivialFibration`) of normal projective
varieties with normalized data `(b, φ, D)` (`IsNormalizedData`), and let `X̃` be the normalization
of `X` in `L = k(X)[t]/(t^b - φ)`, with `ψ ∈ L` the class of `t`. Let
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable root model of `f` (`IsSemistableRootModel`):
`T` is a smooth projective variety with a non-zero rational top form `ω_T`, a morphism `α : T → Y`
and an snc divisor `Σ_T`; `h : V → T` is a morphism of normal projective varieties and `μ_b` acts
on `V` by the automorphisms `ĝ_V` over `T`; `ρ` is a `μ_b`-equivariant morphism `V → X̃`, and
`ν : V → X_T` is a morphism over `T` to the fibration `X_T → T` induced by `α`. The root function
`ψ_V = ρ^* ψ` of `V` is `rootFunction`, and `K_{V/T}` is the relative canonical divisor of `h`
(`relativeCanonicalDivisor`).

For `s ≥ 1`, let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre power of `V` over `T`, with
structure morphism `h^{(s)} : V^{(s)} → T`, projections `p_i : V^{(s)} → V`, relative canonical
divisor `K^{(s)}` and root function `ψ^{(s)} = ∏ᵢ p_i^* ψ_V`. The `s`-th eigensheaf
`𝓕_s ⊆ h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)})` is the subsheaf on which every `γ ∈ μ_b^s` acts by the
character `χ(γ) = ∏ᵢ γ_i`. The stalk of `𝓕_s` at the generic point `η_T` of `T` is
`{((h^{(s)})^* a) ψ^{(s)} : a ∈ k(T)}`.

The generic fibre of `h^{(s)}` is the `s`-fold product of the generic fibre `V_η` of `h`; by flat
base change and the Künneth formula the stalk at `η_T` of `h^{(s)}_* 𝒪(K^{(s)})` is the `s`-fold
tensor power over `k(T)` of the stalk `H` at `η_T` of `h_* 𝒪_V(K_{V/T})`. The group `μ_b` acts on
`H`, which splits into eigenspaces `H_j` on which `γ` acts by `γ^j`, with `H_1 = k(T) ψ_V` by
`IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_one_iff`; the `χ`-eigenspace of the tensor
power is `H_1^{⊗ s} = k(T) ψ^{(s)}`.

## Main results

* `IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff`: a rational function `u` on `V^{(s)}`
  is the germ at `η_T` of a section of `𝓕_s` if and only if `u = ((h^{(s)})^* a) ψ^{(s)}` for some
  rational function `a` on `T`.

## Implementation notes

* `𝓕_s` is `fibrePowerEigensheaf`, whose sections over an open `U ⊆ T` are rational functions on
  `(h^{(s)})⁻¹(U)`, and `ψ^{(s)}` is `fibrePowerRootFunction`. The fibre power is
  `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, with
  `h^{(s)} = Limits.WidePullback.base` and projections `p_i = Limits.WidePullback.π`.
* `rationalFunctionsPullbackHom` pulls back rational functions along morphisms mapping generic
  points of irreducible components to generic points (`MapsGenericPointsToGenericPoints`). The
  hypotheses `hbase` and `hp` of `IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff` assert
  that the flat morphisms `h^{(s)}` and `p_i` map generic points to generic points. As `T` is
  integral, every generic point of `V^{(s)}` lies over `η_T`, so for an open `U ∋ η_T` the rational
  functions on `(h^{(s)})⁻¹(U)` are the rational functions on `V^{(s)}`: restriction from `V^{(s)}`
  is a bijection. Hence the stalk of `𝓕_s` at `η_T` is the set of rational functions `u` on
  `V^{(s)}` whose restriction to `(h^{(s)})⁻¹(U)` lies in `𝓕_s(U)` for some open `U ∋ η_T`.
* The pull-back `(h^{(s)})^* a` of a rational function `a ∈ K(T) = k(T)` is
  `rationalFunctionsPullbackHom` on global sections.
* The instance arguments of `IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff`
  (irreducibility of `t^b - φ` over `k(X)`, integrality of the normalization of `X` in
  `k(X)[t]/(t^b - φ)`, dominance of `ρ`, the conditions on `T`, `V` and `V^{(s)}`) and the Cartier
  property `hωT` of `div_T(ω_T)` are needed to state `𝓕_s` and `ψ^{(s)}`; each holds for a
  semistable root model of a klt-trivial fibration with normalized data.
* [Ambro2004] works over `ℂ`; `IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff` is stated
  over an algebraically closed field `k` of characteristic zero, with `μ_b = rootsOfUnity b k`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite

namespace MMP.Flips

open MMP.Mori

/-- The `s`-th power `V_y^s` of the fibre over `y`. -/
private noncomputable abbrev FibPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) : Scheme.{u} :=
  widePullback (Spec (T.residueField y)) (fun _ : Fin s => h.fiber y)
    (fun _ => h.fiberToSpecResidueField y)

/-- The `s`-th fibre power of `h`. -/
private noncomputable abbrev FibPowZ {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) : Scheme.{u} :=
  widePullback T (fun _ : Fin s => V) (fun _ => h)

/-- The comparison `V_y^s ⟶ V^{(s)}` from the `s`-th fibre power of the fibre `h⁻¹(y)` to the
`s`-th fibre power of `h`. -/
private noncomputable def fibιPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) :
    FibPow h y s ⟶ FibPowZ h s :=
  WidePullback.lift
    (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField y) ≫ T.fromSpecResidueField y)
    (fun i => WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField y) i ≫ h.fiberι y)
    (fun i => by
      have hc : h.fiberι y ≫ h = h.fiberToSpecResidueField y ≫ T.fromSpecResidueField y :=
        pullback.condition
      rw [Category.assoc, hc, ← Category.assoc, WidePullback.π_arrow])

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

section Instances

variable {T V : Scheme.{u}} [IsIntegral T] (h : V ⟶ T) (s : ℕ)

private noncomputable def fibPowIso :
    FibPow h (genericPoint T) s ≅ (WidePullback.base (fun _ : Fin s => h)).fiber (genericPoint T) :=
  (isPullback_fibιPow h (genericPoint T) s).isoPullback

private theorem fibPow_isIntegral [IsIntegral (FibPowZ h s)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    IsIntegral (FibPow h (genericPoint T) s) := by
  haveI : IsIntegral ((WidePullback.base (fun _ : Fin s => h)).fiber (genericPoint T)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint _
  haveI : Nonempty (FibPow h (genericPoint T) s) :=
    ⟨(fibPowIso h s).inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion (fibPowIso h s).hom

private theorem fibPow_isNormal [IsIntegral (FibPowZ h s)] [IsNormal (FibPowZ h s)] :
    IsNormal (FibPow h (genericPoint T) s) := by
  haveI : IsNormal ((WidePullback.base (fun _ : Fin s => h)).fiber (genericPoint T)) :=
    MMP.Scheme.Hom.isNormal_fiber_genericPoint _
  exact isNormal_of_isOpenImmersion (fibPowIso h s).hom

private theorem fibPow_isLocallyNoetherian [IsLocallyNoetherian (FibPowZ h s)] :
    IsLocallyNoetherian (FibPow h (genericPoint T) s) := by
  haveI : IsLocallyNoetherian ((WidePullback.base (fun _ : Fin s => h)).fiber (genericPoint T)) :=
    AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_fiber _ _
  exact isLocallyNoetherian_of_isOpenImmersion (fibPowIso h s).hom

/-- The section `Z ⟶ Z^s` of `p_i`. -/
private noncomputable def powSection {B Z : Scheme.{u}} (g : Z ⟶ B) (s : ℕ) :
    Z ⟶ widePullback B (fun _ : Fin s => Z) (fun _ => g) :=
  WidePullback.lift g (fun _ => 𝟙 Z) (fun _ => Category.id_comp g)

private theorem powSection_π {B Z : Scheme.{u}} (g : Z ⟶ B) (s : ℕ) (i : Fin s) :
    powSection g s ≫ WidePullback.π (fun _ : Fin s => g) i = 𝟙 Z := by
  simp [powSection]

private theorem isDominant_wide_π {B Z : Scheme.{u}} (g : Z ⟶ B) (s : ℕ) (i : Fin s) :
    IsDominant (WidePullback.π (fun _ : Fin s => g) i) := by
  haveI : Surjective (WidePullback.π (fun _ : Fin s => g) i) := ⟨fun y => ⟨(powSection g s) y, by
    rw [← Scheme.Hom.comp_apply, powSection_π]; rfl⟩⟩
  exact ⟨(Scheme.Hom.surjective _).denseRange⟩

private theorem isDominant_wide_base {B Z : Scheme.{u}} (g : Z ⟶ B) [IsDominant g] (s : ℕ) :
    IsDominant (WidePullback.base (fun _ : Fin s => g)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · haveI : IsIso (WidePullback.base (fun _ : Fin 0 => g)) :=
      ⟨⟨WidePullback.lift (𝟙 B) (fun i => i.elim0) (fun i => i.elim0), by
        refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
        simp, by simp⟩⟩
    infer_instance
  · have hπ := isDominant_wide_π g s ⟨0, hs⟩
    have : WidePullback.base (fun _ : Fin s => g) =
        WidePullback.π (fun _ : Fin s => g) ⟨0, hs⟩ ≫ g := (WidePullback.π_arrow _ _).symm
    rw [this]
    infer_instance

end Instances

section FibAut

/-- An automorphism of `V` over `T` restricts to an automorphism of the fibre over `y`. -/
private noncomputable def fibAut {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (e : V ≅ V)
    (he : e.hom ≫ h = h) : h.fiber y ≅ h.fiber y where
  hom := fiberLift h y (h.fiberι y ≫ e.hom) (h.fiberToSpecResidueField y) (by
    rw [Category.assoc, he]; exact pullback.condition)
  inv := fiberLift h y (h.fiberι y ≫ e.inv) (h.fiberToSpecResidueField y) (by
    rw [Category.assoc, (Iso.inv_comp_eq e).mpr he.symm]; exact pullback.condition)
  hom_inv_id := by
    refine fiber_hom_ext h y ?_ ?_
    · rw [Category.assoc, fiberLift_ι, ← Category.assoc, fiberLift_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, fiberLift_snd, fiberLift_snd, Category.id_comp]
  inv_hom_id := by
    refine fiber_hom_ext h y ?_ ?_
    · rw [Category.assoc, fiberLift_ι, ← Category.assoc, fiberLift_ι, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, fiberLift_snd, fiberLift_snd, Category.id_comp]

private theorem fibAut_hom_ι {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (e : V ≅ V)
    (he : e.hom ≫ h = h) : (fibAut h y e he).hom ≫ h.fiberι y = h.fiberι y ≫ e.hom :=
  fiberLift_ι _ _ _ _ _

private theorem fibAut_hom_g {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (e : V ≅ V)
    (he : e.hom ≫ h = h) :
    (fibAut h y e he).hom ≫ h.fiberToSpecResidueField y = h.fiberToSpecResidueField y :=
  fiberLift_snd _ _ _ _ _

private theorem fibAut_refl {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (e : V ≅ V)
    (he : e.hom ≫ h = h) (h1 : e = Iso.refl V) : fibAut h y e he = Iso.refl _ := by
  subst h1
  refine Iso.ext ?_
  refine fiber_hom_ext h y ?_ ?_
  · rw [fibAut_hom_ι]; simp
  · rw [fibAut_hom_g]; simp

/-- The automorphism of the `s`-th power of the fibre induced by automorphisms of the factors is
compatible with the comparison map to the fibre power. -/
private theorem widePullbackAut_fibιPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ)
    (e : Fin s → (V ≅ V)) (he : ∀ i, (e i).hom ≫ h = h) :
    (widePullbackAut (B := Spec (T.residueField y)) (Y := fun _ : Fin s => h.fiber y)
        (fun _ => h.fiberToSpecResidueField y) (fun i => fibAut h y (e i) (he i))
        (fun i => fibAut_hom_g h y (e i) (he i))).hom ≫ fibιPow h y s =
      fibιPow h y s ≫ (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom := by
  refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
  · simp [widePullbackAut, fibιPow, fibAut_hom_ι]
  · simp [widePullbackAut, fibιPow]

end FibAut

section ResidueField

private theorem algebraMap_spec_functionField_bijective {F : Type u} [Field F] :
    letI := MMP.Mori.functionFieldAlgebra (𝟙 (Spec (.of F)))
    Function.Bijective (algebraMap F (Spec (.of F)).functionField) := by
  letI := MMP.Mori.functionFieldAlgebra (𝟙 (Spec (.of F)))
  refine ⟨(algebraMap F _).injective, fun a => ?_⟩
  obtain ⟨U, hx, s, hs⟩ := (Spec (.of F)).presheaf.germ_exist (x := genericPoint (Spec (.of F))) a
  have hU : U = ⊤ := by
    ext y
    have : Subsingleton (Spec (.of F)) := inferInstanceAs (Subsingleton (PrimeSpectrum F))
    rw [Subsingleton.elim y (genericPoint (Spec (.of F)))]
    exact ⟨fun _ => trivial, fun _ => hx⟩
  subst hU
  refine ⟨(Scheme.ΓSpecIso (.of F)).hom.hom s, ?_⟩
  rw [← hs]
  change (Spec (.of F)).presheaf.germ ⊤ (genericPoint (Spec (.of F))) hx
      ((Scheme.Hom.appTop (𝟙 (Spec (.of F)))).hom ((Scheme.ΓSpecIso (.of F)).inv.hom
        ((Scheme.ΓSpecIso (.of F)).hom.hom s))) = _
  simp

private theorem isIso_stalkMap_fromSpecResidueField_generic {T : Scheme.{u}} [IsIntegral T]
    (x : Spec (T.residueField (genericPoint T))) :
    IsIso ((T.fromSpecResidueField (genericPoint T)).stalkMap x) := by
  have hfst := isIso_stalkMap_fiberι_genericPoint' (𝟙 T)
  haveI : IsIso (Scheme.Hom.fiberToSpecResidueField (𝟙 T) (genericPoint T)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact pullback_snd_iso_of_left_iso _ _
  have hc : Scheme.Hom.fiberι (𝟙 T) (genericPoint T) ≫ 𝟙 T =
      Scheme.Hom.fiberToSpecResidueField (𝟙 T) (genericPoint T) ≫
        T.fromSpecResidueField (genericPoint T) :=
    pullback.condition
  have : T.fromSpecResidueField (genericPoint T) =
      inv (Scheme.Hom.fiberToSpecResidueField (𝟙 T) (genericPoint T)) ≫
        Scheme.Hom.fiberι (𝟙 T) (genericPoint T) := by
    rw [IsIso.eq_inv_comp, ← hc, Category.comp_id]
  rw [this, Scheme.Hom.stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hfst _) inferInstance

private instance isDominant_fromSpecResidueField_generic {T : Scheme.{u}} [IsIntegral T] :
    IsDominant (T.fromSpecResidueField (genericPoint T)) := by
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range, Scheme.range_fromSpecResidueField]
  exact (genericPoint_spec T).def

private theorem bijective_functionFieldMap_of_isIso' {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [IsIso (f.stalkMap (genericPoint X))] :
    Function.Bijective (functionFieldMap f) := by
  unfold functionFieldMap
  have : IsIso ((Y.presheaf.stalkCongr
      (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint X)) := inferInstance
  exact ConcreteCategory.bijective_of_isIso _

/-- The pull-back of a constant along a dominant morphism over `Spec κ` is that constant. -/
private theorem functionFieldMap_algebraMap_of_comp_eq' {κ : Type u} [Field κ]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of κ))
    (sY : Y ⟶ Spec (.of κ)) (p : Y ⟶ X) [IsDominant p] (h : p ≫ sX = sY) (c : κ) :
    functionFieldMap p (letI := MMP.Mori.functionFieldAlgebra sX; algebraMap κ X.functionField c) =
      (letI := MMP.Mori.functionFieldAlgebra sY; algebraMap κ Y.functionField c) := by
  subst h
  letI := MMP.Mori.functionFieldAlgebra sX
  letI := MMP.Mori.functionFieldAlgebra (p ≫ sX)
  letI := MMP.Mori.functionFieldMapAlgebra p
  haveI := MMP.Mori.isScalarTower_functionFieldMap sX p
  exact (IsScalarTower.algebraMap_apply κ X.functionField Y.functionField c).symm

/-- For a dominant `g : Y ⟶ Spec κ(η)`, the image of `k(T)` in `k(Y)` along
`Y ⟶ Spec κ(η) ⟶ T` is the image of `κ(η)`. -/
private theorem exists_algebraMap_eq_functionFieldMap_residue {T : Scheme.{u}} [IsIntegral T]
    {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ Spec (.of (T.residueField (genericPoint T))))
    [IsDominant g] :
    letI := MMP.Mori.functionFieldAlgebra g
    (∀ a : T.functionField, ∃ c : T.residueField (genericPoint T),
      functionFieldMap g (functionFieldMap (T.fromSpecResidueField (genericPoint T)) a) =
        algebraMap _ Y.functionField c) ∧
    (∀ c : T.residueField (genericPoint T), ∃ a : T.functionField,
      functionFieldMap g (functionFieldMap (T.fromSpecResidueField (genericPoint T)) a) =
        algebraMap _ Y.functionField c) := by
  letI := MMP.Mori.functionFieldAlgebra g
  letI := MMP.Mori.functionFieldAlgebra (𝟙 (Spec (.of (T.residueField (genericPoint T)))))
  haveI := isIso_stalkMap_fromSpecResidueField_generic (T := T)
    (genericPoint (Spec (T.residueField (genericPoint T))))
  have hΨ := bijective_functionFieldMap_of_isIso' (T.fromSpecResidueField (genericPoint T))
  have hε := algebraMap_spec_functionField_bijective (F := T.residueField (genericPoint T))
  have hD : ∀ c : T.residueField (genericPoint T),
      functionFieldMap g (algebraMap (T.residueField (genericPoint T))
        (Spec (T.residueField (genericPoint T))).functionField c) =
      algebraMap (T.residueField (genericPoint T)) Y.functionField c := fun c =>
    functionFieldMap_algebraMap_of_comp_eq' (𝟙 (Spec (.of (T.residueField (genericPoint T))))) g g
      (Category.comp_id g) c
  constructor
  · intro a
    obtain ⟨c, hc⟩ := hε.2 (functionFieldMap (T.fromSpecResidueField (genericPoint T)) a)
    exact ⟨c, by rw [← hc]; exact hD c⟩
  · intro c
    obtain ⟨a, ha⟩ := hΨ.2 (algebraMap (T.residueField (genericPoint T))
        (Spec (T.residueField (genericPoint T))).functionField c)
    exact ⟨a, by rw [ha]; exact hD c⟩

/-- The structure map `k ⟶ κ(y)` of the residue field of a point of a `k`-scheme. -/
private noncomputable def kToResidue {k : Type u} [Field k] {T : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) (y : T) : k →+* T.residueField y :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ sT.appTop ≫ (T.fromSpecResidueField y).appTop ≫
    (Scheme.ΓSpecIso (T.residueField y)).hom).hom

private theorem algebraMap_functionField_comp_eq {k : Type u} [Field k] {T : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) (y : T) {Y : Scheme.{u}} [IsIntegral Y]
    (g : Y ⟶ Spec (.of (T.residueField y))) (c : k) :
    (letI := MMP.Mori.functionFieldAlgebra (g ≫ T.fromSpecResidueField y ≫ sT);
      algebraMap k Y.functionField c) =
    (letI := MMP.Mori.functionFieldAlgebra g;
      algebraMap (T.residueField y) Y.functionField (kToResidue sT y c)) := by
  change Y.presheaf.germ ⊤ (genericPoint Y) trivial
      ((g ≫ T.fromSpecResidueField y ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) =
    Y.presheaf.germ ⊤ (genericPoint Y) trivial
      (g.appTop.hom ((Scheme.ΓSpecIso (.of (T.residueField y))).inv.hom
        (kToResidue sT y c)))
  congr 1
  have h1 : (Scheme.ΓSpecIso (.of (T.residueField y))).inv.hom (kToResidue sT y c) =
      (T.fromSpecResidueField y).appTop.hom (sT.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) := by
    change (Scheme.ΓSpecIso (T.residueField y)).inv.hom
      ((Scheme.ΓSpecIso (T.residueField y)).hom.hom _) = _
    exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (T.residueField y)) _
  rw [h1]
  rfl

end ResidueField

section RootFunction

/-- The pull-back of rational functions along `p` is `functionFieldMap p`. -/
private theorem rationalFunctionsPullbackHom_eq {X' X : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] (p : X' ⟶ X) [IsDominant p] (hp : MapsGenericPointsToGenericPoints p)
    (a : RationalFunctions X) :
    rationalFunctionsEquivFunctionField X' (rationalFunctionsPresheafTopEquiv X'
      (rationalFunctionsPullbackHom hp (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
        ((rationalFunctionsPresheafTopEquiv X).symm a))) =
    functionFieldMap p (rationalFunctionsEquivFunctionField X a) := by
  let Z' : irreducibleComponents X' :=
    ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  set r := rationalFunctionsPresheafTopEquiv X'
      (rationalFunctionsPullbackHom hp (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
        ((rationalFunctionsPresheafTopEquiv X).symm a)) with hr_def
  have h0 := Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
    Z' (rationalFunctionsEquivFunctionField X' r)
  rw [RingEquiv.symm_apply_apply] at h0
  have hr : r Z' = (p.stalkMap (componentGenericPoint X' Z')).hom
      ((X.presheaf.stalkSpecializes (specializes_of_eq (hp Z').choose_spec)).hom
        (a (hp Z').choose)) := rfl
  have h0' : algebraMap (X'.presheaf.stalk (componentGenericPoint X' Z')) X'.functionField
      (r Z') = rationalFunctionsEquivFunctionField X' r := h0
  have hZ := Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
    (hp Z').choose (rationalFunctionsEquivFunctionField X a)
  rw [RingEquiv.symm_apply_apply] at hZ
  have hZ' : algebraMap (X.presheaf.stalk (componentGenericPoint X (hp Z').choose))
      X.functionField (a (hp Z').choose) = rationalFunctionsEquivFunctionField X a := hZ
  rw [← h0', hr, ← hZ']
  rw [← MMP.Mori.algebraMap_stalkSpecializes (specializes_of_eq (hp Z').choose_spec)
    (a (hp Z').choose)]
  exact (MMP.Mori.functionFieldMap_algebraMap_stalk p (componentGenericPoint X' Z') _).symm

private theorem rationalFunctionsEquivFunctionField_fibrePowerRootFunction
    {X : Scheme.{u}} [IsIntegral X] (b : ℕ) (φ : (RationalFunctions X)ˣ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {V : Scheme.{u}} [IsIntegral V]
    (ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization) [IsDominant ρ]
    {T : Scheme.{u}} (h : V ⟶ T) (s : ℕ)
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i)) :
    rationalFunctionsEquivFunctionField (widePullback T (fun _ : Fin s => V) (fun _ => h))
        (fibrePowerRootFunction b φ ρ h s hp :
          RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h))) =
      ∏ i : Fin s, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i)
        (rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V)) := by
  unfold fibrePowerRootFunction
  rw [Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact rationalFunctionsPullbackHom_eq _ (hp i) _

end RootFunction

section GenericFibreAux

private theorem isDominant_fiberι_genericPoint {T V : Scheme.{u}} [IsIntegral T] [IsIntegral V]
    (h : V ⟶ T) [IsDominant h] : IsDominant (h.fiberι (genericPoint T)) := by
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z => ?_
  have hz : genericPoint V ∈ Set.range (h.fiberι (genericPoint T)) := by
    rw [Scheme.Hom.range_fiberι]
    exact map_genericPoint_of_isDominant h
  have : genericPoint V ⤳ z := by
    rw [specializes_iff_mem_closure, (genericPoint_spec V).def]; trivial
  exact closure_mono (Set.singleton_subset_iff.mpr hz) (specializes_iff_mem_closure.mp this)

/-- The coefficient of the restriction `f^♮ D` at `Q` is the coefficient of `D` at any prime
divisor `P` whose generic point is the image of the generic point of `Q`. -/
private theorem coeff_restrictAlong_eq' {R : Type*} [Zero R] {X Y : Scheme.{u}}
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

end GenericFibreAux

section Transfer

/-- The structure morphism of the fibre over `y` over `Spec κ(y)`. -/
private noncomputable abbrev resMap {T V : Scheme.{u}} (h : V ⟶ T) (y : T) :
    h.fiber y ⟶ Spec (.of (T.residueField y)) := h.fiberToSpecResidueField y

/-- The structure morphism of the fibre power of the fibre over `y` over `Spec κ(y)`. -/
private noncomputable abbrev resMapPow {T V : Scheme.{u}} (h : V ⟶ T) (y : T) (s : ℕ) :
    FibPow h y s ⟶ Spec (.of (T.residueField y)) :=
  WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField y)

/-- A constant, pulled back to the generic fibre of `h`, is the corresponding constant of
`κ(η)`. -/
private theorem functionFieldMap_fiberι_algebraMap {k : Type u} [Field k] {T V : Scheme.{u}}
    [IsIntegral T] [IsIntegral V] (sT : T ⟶ Spec (.of k)) (h : V ⟶ T)
    [IsIntegral (h.fiber (genericPoint T))] [IsDominant (h.fiberι (genericPoint T))] (c : k) :
    functionFieldMap (h.fiberι (genericPoint T))
      (letI := MMP.Mori.functionFieldAlgebra (h ≫ sT); algebraMap k V.functionField c) =
    (letI := MMP.Mori.functionFieldAlgebra (resMap h (genericPoint T));
      algebraMap (T.residueField (genericPoint T)) (h.fiber (genericPoint T)).functionField
        (kToResidue sT (genericPoint T) c)) := by
  have hw : h.fiberι (genericPoint T) ≫ h =
      h.fiberToSpecResidueField (genericPoint T) ≫ T.fromSpecResidueField (genericPoint T) :=
    pullback.condition
  have hc : h.fiberι (genericPoint T) ≫ h ≫ sT =
      resMap h (genericPoint T) ≫ T.fromSpecResidueField (genericPoint T) ≫ sT := by
    rw [← Category.assoc, hw, Category.assoc]
  rw [functionFieldMap_algebraMap_of_comp_eq' (h ≫ sT) _ (h.fiberι (genericPoint T)) hc]
  exact algebraMap_functionField_comp_eq sT (genericPoint T) _ c

/-- A constant, pulled back to the fibre power of the generic fibre, is the corresponding constant
of `κ(η)`. -/
private theorem functionFieldMap_fibιPow_algebraMap {k : Type u} [Field k] {T V : Scheme.{u}}
    [IsIntegral T] (sT : T ⟶ Spec (.of k)) (h : V ⟶ T) (s : ℕ)
    [IsIntegral (FibPowZ h s)] [IsIntegral (FibPow h (genericPoint T) s)]
    [IsDominant (fibιPow h (genericPoint T) s)] (c : k) :
    functionFieldMap (fibιPow h (genericPoint T) s)
      (letI := MMP.Mori.functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT);
        algebraMap k (FibPowZ h s).functionField c) =
    (letI := MMP.Mori.functionFieldAlgebra (resMapPow h (genericPoint T) s);
      algebraMap (T.residueField (genericPoint T)) (FibPow h (genericPoint T) s).functionField
        (kToResidue sT (genericPoint T) c)) := by
  have hc : fibιPow h (genericPoint T) s ≫ WidePullback.base (fun _ : Fin s => h) ≫ sT =
      resMapPow h (genericPoint T) s ≫ T.fromSpecResidueField (genericPoint T) ≫ sT := by
    rw [← Category.assoc, fibιPow_base, Category.assoc]
  rw [functionFieldMap_algebraMap_of_comp_eq' (WidePullback.base (fun _ : Fin s => h) ≫ sT) _
    (fibιPow h (genericPoint T) s) hc]
  exact algebraMap_functionField_comp_eq sT (genericPoint T) _ c

/-- The eigen-condition on `k(V)` for an automorphism over `T` is the eigen-condition on the
generic fibre for the induced automorphism. -/
private theorem eigenV_iff {k : Type u} [Field k] {T V : Scheme.{u}} [IsIntegral T]
    [IsIntegral V] (sT : T ⟶ Spec (.of k)) (h : V ⟶ T) [IsDominant h]
    [IsIntegral (h.fiber (genericPoint T))] [IsDominant (h.fiberι (genericPoint T))]
    (e : V ≅ V) (he : e.hom ≫ h = h) (c : k) (v : V.functionField) :
    (functionFieldMap e.hom v =
      (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
        ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) * v) ↔
    (functionFieldMap (fibAut h (genericPoint T) e he).hom
        (functionFieldMap (h.fiberι (genericPoint T)) v) =
      (letI := MMP.Mori.functionFieldAlgebra (resMap h (genericPoint T));
        algebraMap (T.residueField (genericPoint T)) (h.fiber (genericPoint T)).functionField
          (kToResidue sT (genericPoint T) c)) * functionFieldMap (h.fiberι (genericPoint T)) v) := by
  have hφ : functionFieldMap (fibAut h (genericPoint T) e he).hom
      (functionFieldMap (h.fiberι (genericPoint T)) v) =
      functionFieldMap (h.fiberι (genericPoint T)) (functionFieldMap e.hom v) := by
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (fibAut_hom_ι h _ e he),
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  rw [hφ, ← functionFieldMap_fiberι_algebraMap sT h c, ← map_mul]
  exact (functionFieldMap (h.fiberι (genericPoint T))).injective.eq_iff.symm

/-- The eigen-condition on `k(V^{(s)})` for the automorphism of the fibre power is the
eigen-condition on the fibre power of the generic fibre. -/
private theorem eigenW_iff {k : Type u} [Field k] {T V : Scheme.{u}} [IsIntegral T]
    (sT : T ⟶ Spec (.of k)) (h : V ⟶ T) (s : ℕ)
    [IsIntegral (FibPowZ h s)] [IsIntegral (FibPow h (genericPoint T) s)]
    [IsDominant (fibιPow h (genericPoint T) s)]
    (e : Fin s → (V ≅ V)) (he : ∀ i, (e i).hom ≫ h = h) (c : k)
    (w : (FibPowZ h s).functionField) :
    (functionFieldMap (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
        w =
      ((FibPowZ h s).presheaf.germ ⊤ (genericPoint (FibPowZ h s)) trivial).hom
        ((WidePullback.base (fun _ : Fin s => h) ≫ sT).appTop.hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom c)) * w) ↔
    (functionFieldMap (widePullbackAut (B := Spec (T.residueField (genericPoint T)))
        (Y := fun _ : Fin s => h.fiber (genericPoint T))
        (fun _ => h.fiberToSpecResidueField (genericPoint T))
        (fun i => fibAut h (genericPoint T) (e i) (he i))
        (fun i => fibAut_hom_g h (genericPoint T) (e i) (he i))).hom
        (functionFieldMap (fibιPow h (genericPoint T) s) w) =
      (letI := MMP.Mori.functionFieldAlgebra (resMapPow h (genericPoint T) s);
        algebraMap (T.residueField (genericPoint T)) (FibPow h (genericPoint T) s).functionField
          (kToResidue sT (genericPoint T) c)) *
        functionFieldMap (fibιPow h (genericPoint T) s) w) := by
  have hφ : functionFieldMap (widePullbackAut (B := Spec (T.residueField (genericPoint T)))
        (Y := fun _ : Fin s => h.fiber (genericPoint T))
        (fun _ => h.fiberToSpecResidueField (genericPoint T))
        (fun i => fibAut h (genericPoint T) (e i) (he i))
        (fun i => fibAut_hom_g h (genericPoint T) (e i) (he i))).hom
        (functionFieldMap (fibιPow h (genericPoint T) s) w) =
      functionFieldMap (fibιPow h (genericPoint T) s)
        (functionFieldMap (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
          w) := by
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr
        (widePullbackAut_fibιPow h (genericPoint T) s e he),
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  rw [hφ, ← functionFieldMap_fibιPow_algebraMap sT h s c, ← map_mul]
  exact (functionFieldMap (fibιPow h (genericPoint T) s)).injective.eq_iff.symm

/-- A prime divisor is horizontal over an integral scheme exactly when its generic point lies
over the generic point. -/
private theorem isHorizontal_iff_map_genericPoint' {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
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

/-- The pull-back along an automorphism over `T` preserves the horizontal effectivity condition
when the divisor is invariant. -/
private theorem horizontal_nonneg_functionFieldMap {T V : Scheme.{u}} [IsIntegral T]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] (h : V ⟶ T) [IsDominant h]
    (K : Divisor V) (e : V ≅ V) (he : e.hom ≫ h = h)
    (hKe : ∀ P P' : MMP.Mori.PrimeDivisor V, e.hom P'.genericPoint = P.genericPoint →
      K.coeff P' = K.coeff P) (v : V.functionField)
    (hv : ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
      0 ≤ Scheme.ord v Q.genericPoint + K.coeff Q) :
    ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
      0 ≤ Scheme.ord (functionFieldMap e.hom v) Q.genericPoint + K.coeff Q := by
  intro Q hQ
  have hc : Order.coheight (e.hom Q.genericPoint) = 1 := by
    rw [coheight_eq_of_isOpenImmersion e.hom]
    exact Q.coheight_genericPoint
  set P : MMP.Mori.PrimeDivisor V :=
    AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e.hom Q.genericPoint) hc with hP
  have hPgp : P.genericPoint = e.hom Q.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  have hPh : P.IsHorizontal h := by
    rw [isHorizontal_iff_map_genericPoint'] at hQ ⊢
    rw [hPgp, ← Scheme.Hom.comp_apply, he]
    exact hQ
  haveI := IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom Q.genericPoint
  rw [MMP.Positivity.ord_functionFieldMap_of_isIso e.hom Q P hPgp.symm,
    hKe P Q hPgp.symm]
  exact hv P hPh

/-- The automorphism of the generic fibre induced by an automorphism of `V` over `T` preserving
`K_{V/T}` preserves `H⁰(V_η, N)`. -/
private theorem mem_divisorialSubmodule_fibAut {T V : Scheme.{u}} [IsIntegral T]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] (h : V ⟶ T) [IsDominant h]
    [IsIntegral (h.fiber (genericPoint T))] [IsLocallyNoetherian (h.fiber (genericPoint T))]
    [IsNormal (h.fiber (genericPoint T))] [IsDominant (h.fiberι (genericPoint T))]
    (K : Divisor V) (N : Divisor (h.fiber (genericPoint T)))
    (hbij : Function.Bijective (functionFieldMap (h.fiberι (genericPoint T))))
    (hhor : ∀ u : (RationalFunctions V)ˣ,
      (∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h → 0 ≤ Q.ord u + K.coeff Q) ↔
        (rationalFunctionsPresheafTopEquiv (h.fiber (genericPoint T))).symm
            ((rationalFunctionsEquivFunctionField (h.fiber (genericPoint T))).symm
              (functionFieldMap (h.fiberι (genericPoint T))
                (rationalFunctionsEquivFunctionField V (u : RationalFunctions V)))) ∈
          N.divisorialSubmodule ⊤)
    (e : V ≅ V) (he : e.hom ≫ h = h)
    (hKe : ∀ P P' : MMP.Mori.PrimeDivisor V, e.hom P'.genericPoint = P.genericPoint →
      K.coeff P' = K.coeff P)
    (u : (h.fiber (genericPoint T)).functionField)
    (hu : (rationalFunctionsPresheafTopEquiv (h.fiber (genericPoint T))).symm
        ((rationalFunctionsEquivFunctionField (h.fiber (genericPoint T))).symm u) ∈
      N.divisorialSubmodule ⊤) :
    (rationalFunctionsPresheafTopEquiv (h.fiber (genericPoint T))).symm
        ((rationalFunctionsEquivFunctionField (h.fiber (genericPoint T))).symm
          (functionFieldMap (fibAut h (genericPoint T) e he).hom u)) ∈
      N.divisorialSubmodule ⊤ := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [map_zero, map_zero, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨v, rfl⟩ := hbij.2 u
  have hv0 : v ≠ 0 := fun h0 => hu0 (by rw [h0, map_zero])
  let uV : (RationalFunctions V)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField V).symm.toRingHom.toMonoidHom (Units.mk0 v hv0)
  have hψ : rationalFunctionsEquivFunctionField V (uV : RationalFunctions V) = v := by
    simp [uV]
  have hv0' : functionFieldMap e.hom v ≠ 0 := fun h0 =>
    hv0 ((functionFieldMap e.hom).injective (by rw [h0, map_zero]))
  let uV' : (RationalFunctions V)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField V).symm.toRingHom.toMonoidHom
      (Units.mk0 _ hv0')
  have hψ' : rationalFunctionsEquivFunctionField V (uV' : RationalFunctions V) =
      functionFieldMap e.hom v := by
    simp [uV']
  have hhor1 := (hhor uV).2 (by rw [hψ]; exact hu)
  have hφ : functionFieldMap (fibAut h (genericPoint T) e he).hom
      (functionFieldMap (h.fiberι (genericPoint T)) v) =
      functionFieldMap (h.fiberι (genericPoint T)) (functionFieldMap e.hom v) := by
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (fibAut_hom_ι h _ e he),
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  rw [hφ, ← hψ']
  refine (hhor uV').1 ?_
  intro Q hQ
  rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField', hψ']
  refine horizontal_nonneg_functionFieldMap h K e he hKe v ?_ Q hQ
  intro Q' hQ'
  have := hhor1 Q' hQ'
  rwa [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
    hψ] at this

/-- Every non-zero rational function is the image of a unit of `K(X)`. -/
private theorem exists_unit_eq {X : Scheme.{u}} [IsIntegral X] (v : X.functionField)
    (hv : v ≠ 0) :
    ∃ u : (RationalFunctions X)ˣ, rationalFunctionsEquivFunctionField X (u : RationalFunctions X) = v :=
  ⟨Units.map (rationalFunctionsEquivFunctionField X).symm.toRingHom.toMonoidHom (Units.mk0 v hv),
    by simp⟩

/-- A morphism to the spectrum of a field from a non-empty scheme is dominant. -/
private theorem isDominant_of_toSpecField {κ : Type u} [Field κ] {Y : Scheme.{u}} [Nonempty Y]
    (g : Y ⟶ Spec (.of κ)) : IsDominant g := by
  refine ⟨?_⟩
  have : Subsingleton (Spec (.of κ)) := inferInstanceAs (Subsingleton (PrimeSpectrum κ))
  intro x
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [Subsingleton.elim x (g y)]
  exact subset_closure ⟨y, rfl⟩

end Transfer

section Core

/-- `u` is a global section of `𝒪(N)`, read in the function field. -/
private abbrev InSub {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (N : Divisor Z) (u : Z.functionField) : Prop :=
  (rationalFunctionsPresheafTopEquiv Z).symm ((rationalFunctionsEquivFunctionField Z).symm u) ∈
    N.divisorialSubmodule ⊤

/-- A rational function is zero or satisfies a condition on its order along prime divisors
exactly when its image lies in the sections of `𝒪(D)`, if this holds for non-zero rational
functions, seen as units of `K(X)`. -/
private theorem or_iff_inSub {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] (r : X.functionField →+* Z.functionField)
    (D : Divisor Z) (P : X.functionField → Prop)
    (hP : ∀ u : (RationalFunctions X)ˣ,
      P (rationalFunctionsEquivFunctionField X (u : RationalFunctions X)) ↔
        InSub D (r (rationalFunctionsEquivFunctionField X (u : RationalFunctions X))))
    (w : X.functionField) : (w = 0 ∨ P w) ↔ InSub D (r w) := by
  by_cases hw : w = 0
  · subst hw
    simp only [map_zero, true_or, true_iff]
    show _ ∈ _
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨u, hu⟩ := exists_unit_eq w hw
    have := hP u
    rw [hu] at this
    simp only [hw, false_or]
    exact this

/-- The `μ_b`-action on the generic fibre: the monoid homomorphism `μ_b → κ(η)`. -/
private noncomputable def chi0 {k : Type u} [Field k] {T : Scheme.{u}} (sT : T ⟶ Spec (.of k))
    (y : T) (b : ℕ) : rootsOfUnity b k →* T.residueField y :=
  ((kToResidue sT y).toMonoidHom.comp (Units.coeHom k)).comp (rootsOfUnity b k).subtype

private theorem chi0_apply {k : Type u} [Field k] {T : Scheme.{u}} (sT : T ⟶ Spec (.of k))
    (y : T) (b : ℕ) (γ : rootsOfUnity b k) : chi0 sT y b γ = kToResidue sT y ((γ : kˣ) : k) :=
  rfl

/-- Suppose the rational functions `v` on `V` that are `μ_b`-eigenvectors with `ord_Q v + K_Q ≥ 0`
along every horizontal prime divisor `Q` are exactly the `h^* a · ψ` with `a ∈ k(T)`. Then a
rational function `w` on `V^{(s)}` restricts, on the `s`-th power of the generic fibre of `h`, to a
section of `𝒪(∑ᵢ p_i^* N)` that is an eigenvector of character `∏ᵢ γ_i` for every
`γ : Fin s → μ_b` if and only if `w = (h^{(s)})^* a · ∏ᵢ p_i^* ψ` for some `a ∈ k(T)`. -/
private theorem exists_iff_mem_span_prod {k : Type u} [Field k] {T V : Scheme.{u}}
    [IsIntegral T] [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    (sT : T ⟶ Spec (.of k)) (h : V ⟶ T) [IsDominant h] {b : ℕ}
    (gV : rootsOfUnity b k → (V ≅ V)) (hgV : ∀ g, (gV g).hom ≫ h = h)
    (hgV1 : gV 1 = Iso.refl V) (s : ℕ)
    [IsIntegral (h.fiber (genericPoint T))] [IsLocallyNoetherian (h.fiber (genericPoint T))]
    [IsNormal (h.fiber (genericPoint T))] [IsDominant (h.fiberι (genericPoint T))]
    [IsProper (h.fiberToSpecResidueField (genericPoint T))]
    [IsIntegral (FibPowZ h s)] [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    [IsIntegral (FibPow h (genericPoint T) s)] [IsLocallyNoetherian (FibPow h (genericPoint T) s)]
    [IsNormal (FibPow h (genericPoint T) s)] [CompactSpace (FibPow h (genericPoint T) s)]
    [IsDominant (fibιPow h (genericPoint T) s)]
    [∀ i, IsDominant (WidePullback.π
      (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i)]
    (K : Divisor V) (N : Divisor (h.fiber (genericPoint T))) (hN : N.IsCartier)
    (hbijZ : Function.Bijective (functionFieldMap (h.fiberι (genericPoint T))))
    (hbijι : Function.Bijective (functionFieldMap (fibιPow h (genericPoint T) s)))
    (hhor : ∀ u : (RationalFunctions V)ˣ,
      (∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h → 0 ≤ Q.ord u + K.coeff Q) ↔
        InSub N (functionFieldMap (h.fiberι (genericPoint T))
          (rationalFunctionsEquivFunctionField V (u : RationalFunctions V))))
    (hKinv : ∀ (γ : rootsOfUnity b k) (P P' : MMP.Mori.PrimeDivisor V),
      (gV γ).hom P'.genericPoint = P.genericPoint → K.coeff P' = K.coeff P)
    (ψ : V.functionField)
    (P1 : ∀ v : V.functionField,
      ((∀ γ : rootsOfUnity b k, functionFieldMap (gV γ).hom v =
        (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
          ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((γ : kˣ) : k))) * v) ∧
        (v = 0 ∨ ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
          0 ≤ Scheme.ord v Q.genericPoint + K.coeff Q)) ↔
      ∃ a : T.functionField, v = functionFieldMap h a * ψ)
    (w : (FibPowZ h s).functionField) :
    (letI := MMP.Mori.functionFieldAlgebra (resMapPow h (genericPoint T) s);
      (InSub (∑ i : Fin s, Divisor.pullback
          (f := WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i)
          N hN (fun Zc => map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) N Zc))
          (functionFieldMap (fibιPow h (genericPoint T) s) w) ∧
        ∀ γ : Fin s → rootsOfUnity b k,
          functionFieldMap (widePullbackAut (B := Spec (T.residueField (genericPoint T)))
              (Y := fun _ : Fin s => h.fiber (genericPoint T))
              (fun _ => h.fiberToSpecResidueField (genericPoint T))
              (fun i => fibAut h (genericPoint T) (gV (γ i)) (hgV (γ i)))
              (fun i => fibAut_hom_g h (genericPoint T) (gV (γ i)) (hgV (γ i)))).hom
              (functionFieldMap (fibιPow h (genericPoint T) s) w) =
            algebraMap (T.residueField (genericPoint T))
              (FibPow h (genericPoint T) s).functionField
              (∏ i, chi0 sT (genericPoint T) b (γ i)) *
            functionFieldMap (fibιPow h (genericPoint T) s) w)) ↔
    ∃ a : T.functionField, w = functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
      ∏ i : Fin s, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) ψ := by
  classical
  letI instZ : Algebra (T.residueField (genericPoint T))
      (h.fiber (genericPoint T)).functionField :=
    MMP.Mori.functionFieldAlgebra (resMap h (genericPoint T))
  letI instZs : Algebra (T.residueField (genericPoint T))
      (FibPow h (genericPoint T) s).functionField :=
    MMP.Mori.functionFieldAlgebra (resMapPow h (genericPoint T) s)
  haveI hbZD : IsDominant (resMapPow h (genericPoint T) s) := isDominant_of_toSpecField _
  have hσg : ∀ γ : rootsOfUnity b k, (fibAut h (genericPoint T) (gV γ) (hgV γ)).hom ≫
      resMap h (genericPoint T) = resMap h (genericPoint T) :=
    fun γ => fibAut_hom_g h _ _ _
  have hσ1 : fibAut h (genericPoint T) (gV 1) (hgV 1) = Iso.refl _ :=
    fibAut_refl h _ _ _ hgV1
  have hσN : ∀ (γ : rootsOfUnity b k) (u : (h.fiber (genericPoint T)).functionField),
      InSub N u → InSub N (functionFieldMap (fibAut h (genericPoint T) (gV γ) (hgV γ)).hom u) :=
    fun γ u hu => mem_divisorialSubmodule_fibAut h K N hbijZ hhor (gV γ) (hgV γ) (hKinv γ) u hu
  have EL := Divisor.mem_eigen_divisorialSubmodule_sum_pullback_iff_mem_span_prod
    (resMap h (genericPoint T)) N hN s (chi0 sT (genericPoint T) b)
    (fun γ => fibAut h (genericPoint T) (gV γ) (hgV γ)) hσg hσ1 hσN
    (functionFieldMap (fibιPow h (genericPoint T) s) w)
  have T1 : ∀ (i : Fin s) (y : V.functionField),
      functionFieldMap (fibιPow h (genericPoint T) s)
        (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) y) =
      functionFieldMap (WidePullback.π
        (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i)
        (functionFieldMap (h.fiberι (genericPoint T)) y) := by
    intro i y
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr
        (fibιPow_π h (genericPoint T) s i),
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  have T2 : ∀ a : T.functionField,
      functionFieldMap (fibιPow h (genericPoint T) s)
        (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a) =
      functionFieldMap (resMapPow h (genericPoint T) s)
        (functionFieldMap (T.fromSpecResidueField (genericPoint T)) a) := by
    intro a
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr
        (fibιPow_base h (genericPoint T) s),
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  have T3 : ∀ (i : Fin s) (a : T.functionField),
      functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (functionFieldMap h a) =
      functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a := by
    intro i a
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr
        (WidePullback.π_arrow (fun _ : Fin s => h) i)]
  obtain ⟨hA, hB⟩ := exists_algebraMap_eq_functionFieldMap_residue
    (resMapPow h (genericPoint T) s)
  have hhor' : ∀ v : V.functionField,
      (v = 0 ∨ ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
        0 ≤ Scheme.ord v Q.genericPoint + K.coeff Q) ↔
      InSub N (functionFieldMap (h.fiberι (genericPoint T)) v) := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp only [map_zero, true_or, true_iff]
      show _ ∈ _
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨uV, hψ⟩ := exists_unit_eq v hv
      have := hhor uV
      rw [hψ] at this
      simp only [hv, false_or]
      rw [← this]
      refine forall₂_congr fun Q _ => ?_
      rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField', hψ]
  constructor
  · rintro ⟨hM, hE⟩
    have hspan := EL.1 ⟨hM, hE⟩
    have key : ∀ F ∈ Submodule.span (T.residueField (genericPoint T))
        {x | ∃ u : Fin s → (h.fiber (genericPoint T)).functionField,
          (∀ i, InSub N (u i) ∧ ∀ γ : rootsOfUnity b k,
            functionFieldMap (fibAut h (genericPoint T) (gV γ) (hgV γ)).hom (u i) =
              algebraMap (T.residueField (genericPoint T))
                (h.fiber (genericPoint T)).functionField
                (chi0 sT (genericPoint T) b γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π
            (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) (u i)},
        ∃ a : T.functionField, F = functionFieldMap (fibιPow h (genericPoint T) s)
          (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a *
            ∏ i : Fin s, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) ψ) := by
      intro F hF
      induction hF using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, hu, rfl⟩ := hx
        have hu1 := fun i => (hu i).1
        have hu2 := fun i => (hu i).2
        choose v hv using fun i => hbijZ.2 (u i)
        have hvP : ∀ i, ∃ a : T.functionField, v i = functionFieldMap h a * ψ := by
          intro i
          refine (P1 (v i)).1 ⟨fun γ => ?_, ?_⟩
          · have := hu2 i γ
            rw [← hv i] at this
            exact (eigenV_iff sT h (gV γ) (hgV γ) ((γ : kˣ) : k) (v i)).2 this
          · exact (hhor' (v i)).2 (by rw [hv i]; exact hu1 i)
        choose a ha using hvP
        refine ⟨∏ i, a i, ?_⟩
        have hi : ∀ i, functionFieldMap (WidePullback.π
            (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) (u i) =
            functionFieldMap (fibιPow h (genericPoint T) s)
              (functionFieldMap (WidePullback.base (fun _ : Fin s => h)) (a i) *
                functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) ψ) := by
          intro i
          rw [← hv i, ← T1 i, ha i, map_mul (functionFieldMap (WidePullback.π
            (fun _ : Fin s => h) i)), T3]
        rw [Finset.prod_congr rfl (fun i _ => hi i), ← map_prod, Finset.prod_mul_distrib,
          ← map_prod]
      | zero => exact ⟨0, by rw [map_zero, zero_mul, map_zero]⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨a', rfl⟩ := hy
        exact ⟨a + a', by rw [map_add, add_mul, map_add]⟩
      | smul c x _ hx =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨a', ha'⟩ := hB c
        refine ⟨a' * a, ?_⟩
        rw [Algebra.smul_def, ← ha', ← T2, ← map_mul, map_mul (functionFieldMap
          (WidePullback.base (fun _ : Fin s => h))), mul_assoc]
    obtain ⟨a, ha⟩ := key _ hspan
    exact ⟨a, hbijι.1 ha⟩
  · rintro ⟨a, ha⟩
    have hψ := (P1 ψ).2 ⟨1, by rw [map_one, one_mul]⟩
    have hM0 : InSub N (functionFieldMap (h.fiberι (genericPoint T)) ψ) := (hhor' ψ).1 hψ.2
    apply EL.2
    obtain ⟨c, hc⟩ := hA a
    have hx0 : (∏ i, functionFieldMap (WidePullback.π
        (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i)
        (functionFieldMap (h.fiberι (genericPoint T)) ψ)) ∈
        Submodule.span (T.residueField (genericPoint T))
        {x | ∃ u : Fin s → (h.fiber (genericPoint T)).functionField,
          (∀ i, InSub N (u i) ∧ ∀ γ : rootsOfUnity b k,
            functionFieldMap (fibAut h (genericPoint T) (gV γ) (hgV γ)).hom (u i) =
              algebraMap (T.residueField (genericPoint T))
                (h.fiber (genericPoint T)).functionField
                (chi0 sT (genericPoint T) b γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π
            (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) (u i)} :=
      Submodule.subset_span ⟨fun _ => functionFieldMap (h.fiberι (genericPoint T)) ψ,
        fun _ => ⟨hM0, fun γ =>
          (eigenV_iff sT h (gV γ) (hgV γ) ((γ : kˣ) : k) ψ).1 (hψ.1 γ)⟩, rfl⟩
    have := Submodule.smul_mem _ c hx0
    rw [Algebra.smul_def] at this
    rw [ha, map_mul, T2, hc, map_prod]
    simp only [T1]
    exact this

end Core

set_option maxHeartbeats 4000000 in
/-- The assertion of `IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff`. -/
private theorem IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff_aux
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)))
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (u : RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h))) :
    (∃ U : T.Opens, genericPoint T ∈ U ∧
      (rationalFunctionsPresheaf _).map
          (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv _).symm u) ∈
        fibrePowerEigensheaf sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U) ↔
      ∃ a : RationalFunctions T,
        u = rationalFunctionsPresheafTopEquiv _
            (rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm a)) *
          (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) := by
  classical
  have hf' : ∀ U : Y.Opens, IsIso (f.app U) := hf.1.isIso_app
  have hb : 0 < b := hf.2.2.2.2.2.2.1
  obtain ⟨hWn, hWp⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf' hφ hb s
  haveI hWint : IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
    hWn.1.toIsIntegral
  haveI hWcpt : CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) := by
    haveI : AlgebraicGeometry.IsVariety k (WidePullback.base (fun _ : Fin s => h) ≫ sT) := hWn.1
    exact QuasiCompact.compactSpace_of_compactSpace (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI hbaseD : IsDominant (WidePullback.base (fun _ : Fin s => h)) := isDominant_wide_base h s
  haveI hπD : ∀ i : Fin s, IsDominant (WidePullback.π (fun _ : Fin s => h) i) :=
    fun i => isDominant_wide_π h s i
  have hTproj : AlgebraicGeometry.IsProjectiveVariety k sT := hM.isProjectiveVariety_T
  haveI : IsSeparated sT := hTproj.toIsVariety.toIsSeparated
  have hVproj : AlgebraicGeometry.IsProjectiveVariety k (h ≫ sT) := hM.isProjectiveVariety_V
  haveI : IsProper (h ≫ sT) :=
    ((isProjectiveVariety_iff_isProjective' k _).mp hVproj).2.isProper
  haveI hhP : IsProper h := IsProper.of_comp h sT
  have hpbZ : IsPullback (h.fiberι (genericPoint T)) (h.fiberToSpecResidueField (genericPoint T))
      h (T.fromSpecResidueField (genericPoint T)) :=
    IsPullback.of_hasPullback h (T.fromSpecResidueField (genericPoint T))
  haveI hgP : IsProper (h.fiberToSpecResidueField (genericPoint T)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) hpbZ hhP
  haveI hZint : IsIntegral (h.fiber (genericPoint T)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint h
  haveI hZnorm : IsNormal (h.fiber (genericPoint T)) :=
    MMP.Scheme.Hom.isNormal_fiber_genericPoint h
  haveI hZcpt : CompactSpace (h.fiber (genericPoint T)) :=
    QuasiCompact.compactSpace_of_compactSpace (h.fiberToSpecResidueField (genericPoint T))
  haveI hZloc : IsLocallyNoetherian (h.fiber (genericPoint T)) :=
    AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_fiber _ _
  haveI hZdom : IsDominant (h.fiberι (genericPoint T)) := isDominant_fiberι_genericPoint h
  haveI hZsint : IsIntegral (FibPow h (genericPoint T) s) := fibPow_isIntegral h s
  haveI hZsnorm : IsNormal (FibPow h (genericPoint T) s) := fibPow_isNormal h s
  haveI hZsloc : IsLocallyNoetherian (FibPow h (genericPoint T) s) :=
    fibPow_isLocallyNoetherian h s
  haveI hWP : IsProper (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    ((isProjectiveVariety_iff_isProjective' k _).mp hWp).2.isProper
  haveI hWbP : IsProper (WidePullback.base (fun _ : Fin s => h)) := IsProper.of_comp _ sT
  haveI hZsbP : IsProper (WidePullback.base
      (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (isPullback_fibιPow h (genericPoint T) s) hWbP
  haveI hZscpt : CompactSpace (FibPow h (genericPoint T) s) :=
    QuasiCompact.compactSpace_of_compactSpace
      (WidePullback.base (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)))
  haveI : IsNoetherian (h.fiber (genericPoint T)) := {}
  haveI : TopologicalSpace.NoetherianSpace (h.fiber (genericPoint T)) := inferInstance
  have gf := hM.horizontal_nonneg_iff_mem_divisorialSubmodule_genericFibre hf' hφ hb rfl hωT s
  have gf2 := gf (DivisorWithCoeffs.restrictAlong (h.fiberι (genericPoint T)) _)
    (fun Q P hQP => coeff_restrictAlong_eq' (h.fiberι (genericPoint T)) _ hQP.symm)
  have hgV1 : gV 1 = Iso.refl V := by
    have h1 := hM.gV_mul 1 1
    rw [mul_one] at h1
    have h2 : (gV 1).hom ≫ (gV 1).hom = (gV 1).hom ≫ 𝟙 V := by rw [h1, Category.comp_id]
    exact Iso.ext ((cancel_epi (gV 1).hom).mp h2)
  have hπaut : ∀ γ : rootsOfUnity b k, (gV γ).hom ≫ (ρ ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) = ρ ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization := by
    intro γ
    have h1 := hM.gV_comp_ρ γ
    rw [← Category.assoc, h1, Category.assoc]
    congr 1
    dsimp only [rootCoverAut]
    rw [Scheme.Hom.normalizationDesc_comp]
  have P1 : ∀ v : V.functionField,
      ((∀ γ : rootsOfUnity b k, functionFieldMap (gV γ).hom v =
        (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
          ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((γ : kˣ) : k))) * v) ∧
        (v = 0 ∨ ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
          0 ≤ Scheme.ord v Q.genericPoint +
            (relativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap X.functionField
                (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h).coeff Q)) ↔
      ∃ a : T.functionField, v = functionFieldMap h a *
        rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V) := by
    intro v
    rw [← hM.mem_stalk_fibrePowerEigensheaf_one_iff hf hφ hX hY hωT v,
      mem_stalk_eigensheaf_one_iff_ord_add_coeff_nonneg hωT gV v]
    refine and_congr_right fun _ => or_congr_right' fun hv0 => ?_
    obtain ⟨uV, hψ⟩ := exists_unit_eq v hv0
    have key := IsSemistableRootModel.exists_coeff_nonneg_iff_forall_isHorizontal hωT hM uV
    simp only [DivisorWithCoeffs.coeff_add, MMP.Mori.coeff_principalDivisor,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
      hψ] at key
    exact key.symm
  obtain ⟨_, _, _, hbijZ, hN, _, hhor, _, _, hIntZs, hιdom, hbijι, hgen, _, hWhor⟩ := gf2
  haveI hιD : IsDominant (fibιPow h (genericPoint T) s) := hιdom
  haveI hπZD : ∀ i : Fin s, IsDominant (WidePullback.π
      (fun _ : Fin s => h.fiberToSpecResidueField (genericPoint T)) i) :=
    fun i => isDominant_wide_π _ s i
  have M4 := fun w => exists_iff_mem_span_prod sT h gV hM.gV_comp_h hgV1 s _ _ hN hbijZ hbijι hhor
    (fun γ P P' hP => coeff_relativeCanonicalDivisor_eq_of_isIso sX Ω ωT hωT _ h (gV γ).hom
      (hM.gV_comp_h γ) (hπaut γ) P P' hP)
    (rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V)) P1 w
  have hc : ∀ g : Fin s → rootsOfUnity b k,
      kToResidue sT (genericPoint T) (∏ i, ((g i : kˣ) : k)) =
        ∏ i, chi0 sT (genericPoint T) b (g i) := fun g => by rw [map_prod]; rfl
  obtain ⟨w, rfl⟩ := (rationalFunctionsEquivFunctionField
    (widePullback T (fun _ : Fin s => V) (fun _ => h))).symm.surjective u
  refine (mem_stalk_fibrePowerEigensheaf_iff_ord_add_coeff_nonneg hωT gV hM.gV_comp_h w).trans ?_
  refine Iff.trans (b := ∃ a' : T.functionField,
    w = functionFieldMap (WidePullback.base (fun _ : Fin s => h)) a' *
      ∏ i : Fin s, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i)
        (rationalFunctionsEquivFunctionField V (rootFunction b φ ρ : RationalFunctions V))) ?_ ?_
  · refine Iff.trans ?_ (M4 w)
    have hHor := or_iff_inSub (functionFieldMap (fibιPow h (genericPoint T) s)) _
      (fun w => ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        Q.IsHorizontal (WidePullback.base (fun _ : Fin s => h)) →
          0 ≤ ((Scheme.ord w Q.genericPoint : ℤ) : ℚ) +
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap X.functionField
                (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) h s).coeff Q)
      (fun u => by
        refine Iff.trans ?_ (hWhor u)
        refine forall₂_congr fun Q _ => ?_
        rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'])
      w
    refine Iff.trans (and_congr (forall_congr' fun g => ?_) hHor) and_comm
    exact (eigenW_iff sT h s (fun i => gV (g i)) (fun i => hM.gV_comp_h (g i))
      (∏ i, ((g i : kˣ) : k)) w).trans (by rw [hc g])
  · constructor
    · rintro ⟨a', ha'⟩
      refine ⟨(rationalFunctionsEquivFunctionField T).symm a', ?_⟩
      apply (rationalFunctionsEquivFunctionField
        (widePullback T (fun _ : Fin s => V) (fun _ => h))).injective
      rw [RingEquiv.apply_symm_apply, map_mul, rationalFunctionsPullbackHom_eq _ hbase,
        rationalFunctionsEquivFunctionField_fibrePowerRootFunction b φ ρ h s hp,
        RingEquiv.apply_symm_apply]
      exact ha'
    · rintro ⟨a, ha⟩
      refine ⟨rationalFunctionsEquivFunctionField T a, ?_⟩
      have := congrArg (rationalFunctionsEquivFunctionField
        (widePullback T (fun _ : Fin s => V) (fun _ => h))) ha
      rw [RingEquiv.apply_symm_apply, map_mul, rationalFunctionsPullbackHom_eq _ hbase,
        rationalFunctionsEquivFunctionField_fibrePowerRootFunction b φ ρ h s hp] at this
      exact this

/-- **The eigensheaves of fibre powers have rank one.** Let `f : (X, B) → Y` be a klt-trivial
fibration of normal projective varieties over an algebraically closed field of characteristic
zero, with normalized data `(b, φ, D)`, `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root
model of `f` and `s ≥ 1`. Assume that the structure morphism `h^{(s)}` and the projections `p_i` of
the fibre power `V^{(s)}` map generic points to generic points. Then a rational function `u` on
`V^{(s)}` is the germ at the generic point `η_T` of `T` of a section of the eigensheaf `𝓕_s` (its
restriction to `(h^{(s)})⁻¹(U)` lies in `𝓕_s(U)` for some open `U ∋ η_T`) if and only if
`u = ((h^{(s)})^* a) ψ^{(s)}` for some rational function `a` on `T`, where `ψ^{(s)}` is the root
function of `V^{(s)}`. -/
@[mmp "lem_msp_power_rank_one"]
public theorem IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)))
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (u : RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h))) :
    (∃ U : T.Opens, genericPoint T ∈ U ∧
      (rationalFunctionsPresheaf _).map
          (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv _).symm u) ∈
        fibrePowerEigensheaf sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U) ↔
      ∃ a : RationalFunctions T,
        u = rationalFunctionsPresheafTopEquiv _
            (rationalFunctionsPullbackHom hbase (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
              ((rationalFunctionsPresheafTopEquiv T).symm a)) *
          (fibrePowerRootFunction b φ ρ h s hp : RationalFunctions _) :=
  IsSemistableRootModel.mem_stalk_fibrePowerEigensheaf_iff_aux hf hφ hX hY hωT hM hs hbase hp u

end MMP.Flips

end
