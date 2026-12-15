module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField

/-!
# A closed point over a closed point and an étale point

Let `X` be a scheme locally of finite type over a field `k`, `g : W → X` an étale morphism and
`π_X : X_A → X` a morphism with `X_A` locally of finite type over `k` (through `π_X`). If
`x_A ∈ X_A` is a closed point and `w ∈ W` satisfies `g(w) = π_X(x_A)`, then there is a closed
point `w_A` of the fibre product `X_A ×_X W` with `pr_{X_A}(w_A) = x_A` and `pr_W(w_A) = w`.

## Main results

* `AlgebraicGeometry.exists_isClosed_pullback_fst_eq_snd_eq_of_etale`: the statement above.

## Implementation notes

* The source works over `ℂ` with schemes of finite type. The statement here is over an arbitrary
  field `k` and only asks for local finite type: the image `π_X(x_A)` is then closed, the étale
  fibre over it is discrete so `w` is closed, and the closed set of points of `X_A ×_X W` lying
  over `(x_A, w)` is nonempty and so contains a closed point, `X_A ×_X W` being Jacobson.
* `X_A` is a `k`-scheme through `π_X ≫ s_X`, so `π_X` is a `k`-morphism; `W` is a `k`-scheme
  through `g ≫ s_X`, which is locally of finite type since `g` is étale.
-/

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Étale morphisms are locally quasi-finite. -/
private theorem etale_locallyQuasiFinite {X W : Scheme.{u}} (g : W ⟶ X) [Etale g] :
    LocallyQuasiFinite g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h : RingHom.Etale (g.appLE U V e).hom := HasRingHomProperty.appLE @Etale g ‹_› U V e
  unfold RingHom.QuasiFinite
  letI := (g.appLE U V e).hom.toAlgebra
  have h2 : Algebra.Etale _ _ := h
  exact inferInstance

/-- A point of an étale scheme over a closed point is closed. -/
private theorem isClosed_singleton_of_etale_of_isClosed_image {X W : Scheme.{u}} (g : W ⟶ X)
    [Etale g] {x : X} (hx : IsClosed ({x} : Set X)) {w : W} (hw : g w = x) :
    IsClosed ({w} : Set W) := by
  haveI := etale_locallyQuasiFinite g
  have hd : _root_.IsDiscrete (g ⁻¹' {x}) := g.isDiscrete_preimage_singleton x
  have hF : IsClosed (g ⁻¹' {x}) := hx.preimage g.continuous
  haveI : DiscreteTopology (g ⁻¹' {x}) := hd.to_subtype
  have h1 : IsClosed ({⟨w, hw⟩} : Set (g ⁻¹' {x})) := isClosed_discrete _
  have := (hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp h1
  simpa using this

/-- Over a closed point `x_A` of `X_A` and a point `w` of an étale `W → X` with
`g(w) = π_X(x_A)`, the fibre product `X_A ×_X W` has a closed point mapping to `x_A` and `w`. -/
@[mmp "lem_tsr_ak_upstairs_chart_closed_point"]
public theorem exists_isClosed_pullback_fst_eq_snd_eq_of_etale {k : Type u} [Field k]
    {X W XA : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (g : W ⟶ X) [Etale g] (πX : XA ⟶ X) [LocallyOfFiniteType (πX ≫ sX)]
    (xA : XA) (hxA : IsClosed ({xA} : Set XA)) (w : W) (hw : g w = πX xA) :
    ∃ wA : ↥(pullback πX g), IsClosed ({wA} : Set ↥(pullback πX g)) ∧
      pullback.fst πX g wA = xA ∧ pullback.snd πX g wA = w := by
  haveI : LocallyOfFiniteType (g ≫ sX) := inferInstance
  haveI : LocallyOfFiniteType πX := locallyOfFiniteType_of_comp πX sX
  obtain ⟨-, -, c3⟩ := MMP.closedPoints_of_locallyOfFiniteType_field k
  have hx : IsClosed ({πX xA} : Set X) := c3 (πX ≫ sX) sX πX rfl xA hxA
  have hwc : IsClosed ({w} : Set W) := isClosed_singleton_of_etale_of_isClosed_image g hx hw
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback (f := πX) (g := g) xA w hw.symm
  haveI : LocallyOfFiniteType (pullback.fst πX g ≫ πX ≫ sX) := by
    rw [pullback.condition_assoc]
    infer_instance
  have hZ : IsClosed ((pullback.fst πX g) ⁻¹' {xA} ∩ (pullback.snd πX g) ⁻¹' {w}) :=
    (hxA.preimage (pullback.fst πX g).continuous).inter
      (hwc.preimage (pullback.snd πX g).continuous)
  obtain ⟨t', ht'Z, ht'c⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1
    (pullback.fst πX g ≫ πX ≫ sX) _ hZ ⟨t, ht1, ht2⟩
  exact ⟨t', ht'c, ht'Z.1, ht'Z.2⟩

end AlgebraicGeometry
