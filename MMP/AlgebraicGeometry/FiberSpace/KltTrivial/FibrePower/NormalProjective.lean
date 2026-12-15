module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.WeaklySemistable
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp

/-!
# Fibre powers of a semistable root model are normal projective varieties

Over an algebraically closed field of characteristic zero, a semistable root model
(`MMP.Flips.IsSemistableRootModel`) of a fibration of varieties comes with a morphism `h : V ⟶ T`
to a normal projective variety `T`. Every fibre power of `h` over `T`, that is, every wide pullback
of finitely many copies of `h`, is a normal projective variety.

## Main results

* `MMP.Flips.IsSemistableRootModel.isNormalVariety_and_isProjectiveVariety_widePullback`:
  every fibre power of `h` over `T` is a normal projective variety.

## Implementation notes

* The fibre power is the wide pullback `CategoryTheory.Limits.widePullback`, a scheme over the
  ground field through `CategoryTheory.Limits.WidePullback.base` followed by the structure
  morphism of the base.
* The statement holds for every finite number of factors, including zero, where the fibre power
  is the base itself.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

private lemma isIso_widePullback_base_zero' {T : Scheme.{u}} {Z : Fin 0 → Scheme.{u}}
    (g : ∀ i, Z i ⟶ T) : IsIso (WidePullback.base g) :=
  ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
    refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
    simp, by simp⟩⟩

private lemma isVariety_comp_of_isIso (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso f] (g : Y ⟶ Spec (.of k)) [hg : AlgebraicGeometry.IsVariety k g] :
    AlgebraicGeometry.IsVariety k (f ≫ g) := by
  haveI : Nonempty X := ⟨inv f hg.nonempty.some⟩
  haveI : IsIntegral X := isIntegral_of_isOpenImmersion f
  exact {}

private lemma isProjective_comp_of_isIso {X Y S : Scheme.{u}} (f : X ⟶ Y) [IsIso f] {g : Y ⟶ S}
    (hg : IsProjective g) : IsProjective (f ≫ g) := by
  obtain ⟨E, h1, h2, hqc, i', hi', hcomp⟩ := hg
  exact ⟨E, h1, h2, hqc, f ≫ i', inferInstance, by rw [Category.assoc, hcomp]⟩

/-- **Fibre powers of a semistable root model are normal projective varieties.** Let `k` be
algebraically closed of characteristic zero, `f : X ⟶ Y` a dominant morphism with `f.app U` an
isomorphism for every open `U`, `b ≥ 1`, and `φ` a unit of the rational functions of `X` with
`IsNormalizedData f b φ`. For a semistable root model of `f` with root cover `h : V ⟶ T` and
`sT : T ⟶ Spec k`, and for every `s`, the fibre power `V^{(s)} = V ×_T ⋯ ×_T V` (`s` factors), a
`k`-variety through `h^{(s)} ≫ sT`, is a normal projective variety. -/
@[mmp "lem_msp_power_projective"]
public theorem IsSemistableRootModel.isNormalVariety_and_isProjectiveVariety_widePullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ) (hb : 0 < b) (s : ℕ) :
    IsNormalVariety k (WidePullback.base (fun _ : Fin s => h) ≫ sT) ∧
      AlgebraicGeometry.IsProjectiveVariety k (WidePullback.base (fun _ : Fin s => h) ≫ sT) := by
  have hT : AlgebraicGeometry.IsProjectiveVariety k sT := hM.isProjectiveVariety_T
  have hTproj : IsProjective sT := (isProjectiveVariety_iff_isProjective k sT).mp hT
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · haveI : IsIso (WidePullback.base (fun _ : Fin 0 => h)) := isIso_widePullback_base_zero' _
    haveI : AlgebraicGeometry.IsVariety k sT := hT.toIsVariety
    haveI := isVariety_comp_of_isIso k (WidePullback.base (fun _ : Fin 0 => h)) sT
    have hN : IsNormal (widePullback T (fun _ : Fin 0 => V) (fun _ => h)) :=
      isNormal_of_isOpenImmersion (WidePullback.base (fun _ : Fin 0 => h))
    refine ⟨⟨inferInstance, hN⟩, ?_⟩
    exact (isProjectiveVariety_iff_isProjective' k _).mpr
      ⟨inferInstance, isProjective_comp_of_isIso _ hTproj⟩
  · haveI : NeZero s := ⟨hs.ne'⟩
    have hws := hM.isWeaklySemistableWithReducedFibres_widePullback_base hf hφ hb s
    refine ⟨hws.isNormalVariety, ?_⟩
    have hv : AlgebraicGeometry.IsVariety k (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
      hws.isNormalVariety.1
    refine (isProjectiveVariety_iff_isProjective' k _).mpr ⟨hv, ?_⟩
    exact MMP.isProjective_comp hws.isGrothendieckProjective hTproj

end MMP.Flips

end
