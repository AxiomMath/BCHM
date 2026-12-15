module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Prechart
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrechartCriterion
public import MMP.AlgebraicGeometry.Toroidal.Chart.EveryCoordinateRay
public import MMP.AlgebraicGeometry.Toroidal.Chart.FaceChart
public import MMP.AlgebraicGeometry.Toroidal.Chart.RayNonzero
public import MMP.AlgebraicGeometry.Toroidal.Chart.RayOnAxis
public import MMP.AlgebraicGeometry.Toroidal.Chart.RayReduced

/-!
# A fibre criterion for weak semistability

Let `(B, D_B)` be an snc pair (`IsSNCPair`) over an algebraically closed field `k`, `X` a variety
and `f : X → B` a morphism which is toroidal with respect to `(f⁻¹(Supp D_B)_red, D_B)`
(`IsToroidal`, `Mori.preimageDivisor`). Suppose that for every closed point `b ∈ B` every
irreducible component of the fibre `f⁻¹(b)` has dimension `dim X - dim B`, and the scheme-theoretic
fibre `f⁻¹(b) = X ×_B Spec κ(b)` is reduced. Then `f` is weakly semistable over `(B, D_B)`
(`IsWeaklySemistable`).

At a closed point `x` one chooses a toroidal chart centred on the closed orbit of a face `τ`.
No ray of `τ` maps to zero; equidimensionality of the closed fibres puts the image `φ(v_ρ)` of
every primitive ray generator on a coordinate axis, reducedness of the closed fibres makes it a
standard basis vector, and every coordinate is hit by some ray. So `(τ, φ)` is a weakly
semistable cone, the chart is a ws prechart, and the prechart criterion applies.

## Main results

* `isWeaklySemistable_of_isToroidal`: a toroidal morphism with equidimensional, reduced fibres over
  closed points is weakly semistable.

## Implementation notes

* The fibre is Mathlib's scheme-theoretic fibre `f.fiber b`, and dimensions are
  `topologicalKrullDim`, valued in `WithBot ℕ∞`. The identity `dim C = dim X - dim B` is written
  `dim C + dim B = dim X`, which is equivalent because all three dimensions are finite; this is
  the form of the converse,
  `IsWeaklySemistable.topologicalKrullDim_add_eq_of_mem_irreducibleComponents_fiber`.
* [Abramovich–Karu] work over `ℂ`; the statement is made over an arbitrary algebraically closed
  field `k`.
* [Abramovich–Karu] assume `X` normal. Normality follows from the other hypotheses: a toroidal
  chart gives an étale neighbourhood of each closed point which is étale over the smooth
  `V`-scheme `X_σ ×_{𝔸^n} V` with `X_σ` normal, and these neighbourhoods cover `X`. So only that
  `X` is a variety is assumed.
* The definition in [Abramovich–Karu] of a toroidal morphism with respect to `(D_X, D_B)`
  includes the standing assumption `f⁻¹(Supp D_B) ⊆ Supp D_X`, which `IsToroidal` leaves to
  its users. For `D_X = f⁻¹(Supp D_B)_red` it is not assumed: the inclusion
  `Supp D_X ⊆ f⁻¹(Supp D_B)` holds by construction, and the reverse inclusion follows from the
  charts, since the pullback of the coordinate product `t_1 ⋯ t_n` to `X_σ` is a character, whose
  zero locus lies in the toric boundary.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori TopologicalSpace CategoryTheory.Limits TensorProduct

/-- The support of `f⁻¹(Z)_red` lies in `f⁻¹(Z)`: every prime divisor with nonzero coefficient
is a component of `f⁻¹(Z)`. -/
private theorem supp_preimageDivisor_subset {X B : Scheme.{u}} (f : X ⟶ B) (Z : Closeds B) :
    ((preimageDivisor f Z).supp : Set X) ⊆ f.base ⁻¹' (Z : Set B) := by
  classical
  intro x hx
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff] at hx
  obtain ⟨E, hE, hxE⟩ := hx
  by_cases hP : Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support
  · exact hP.1.2 hxE
  · exfalso
    apply hE
    have hterm : ∀ E' : AlgebraicGeometry.PrimeDivisor X,
        (∑ᶠ (_ : Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B))
            E'.support), Finsupp.single E' (1 : ℤ)) E = 0 := by
      intro E'
      rw [finsum_eq_if]
      by_cases h' : Maximal
          (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B)) E'.support
      · have hne : E' ≠ E := by
          rintro rfl
          exact hP h'
        simp [h', Finsupp.single_apply, hne]
      · simp [h']
    rw [DivisorWithCoeffs.coeff_apply]
    unfold preimageDivisor
    by_cases hfin : (Function.support fun E' : AlgebraicGeometry.PrimeDivisor X =>
        ∑ᶠ (_ : Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B))
          E'.support), Finsupp.single E' (1 : ℤ)).Finite
    · rw [finsum_eq_sum _ hfin, Finsupp.finset_sum_apply]
      exact Finset.sum_eq_zero fun E' _ => hterm E'
    · rw [finsum_of_infinite_support hfin]; rfl

/-- **A fibre criterion for weak semistability.** Let `(B, D_B)` be an snc pair over an
algebraically closed field `k`, `X` a variety and `f : X ⟶ B` toroidal with respect to
`(f⁻¹(Supp D_B)_red, D_B)`. If for every closed point `b ∈ B` every irreducible component `C` of
the fibre `f⁻¹(b)` satisfies `dim C + dim B = dim X` and the fibre `X ×_B Spec κ(b)` is reduced,
then `f` is weakly semistable over `(B, D_B)`. -/
@[mmp "lem_tsr_ws_criterion"]
public theorem isWeaklySemistable_of_isToroidal {k : Type u} [Field k] [IsAlgClosed k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hB : IsSNCPair sB DB) (hX : AlgebraicGeometry.IsVariety k (f ≫ sB))
    (hf : IsToroidal sB DB f (preimageDivisor f DB.supp))
    (hdim : ∀ b ∈ closedPoints B, ∀ C ∈ irreducibleComponents (f.fiber b),
      topologicalKrullDim C + topologicalKrullDim B = topologicalKrullDim X)
    (hred : ∀ b ∈ closedPoints B, AlgebraicGeometry.IsReduced (f.fiber b)) :
    IsWeaklySemistable sB DB f := by
  haveI := hX
  haveI := hB.isVariety
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  have hsupp := supp_preimageDivisor_subset f DB.supp
  have hred' : ∀ b : B, IsClosed ({b} : Set B) → AlgebraicGeometry.IsReduced (f.fiber b) :=
    fun b hb => hred b hb
  refine (isWeaklySemistable_of_forall_weaklySemistablePrechart hX ?_).2.2
  intro x hx
  obtain ⟨c0⟩ := hf x hx
  letI := c0.addCommGroup
  letI := c0.free
  letI := c0.finite
  obtain ⟨τ, hτσ, hface, W, p, w, cc, hp, hpx, hpb, hvar, hcc, hccsnd, hpre, hzl⟩ :=
    c0.exists_face_mem_zeroLocus_orbitIdeal
  have hrp := PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient hface
    c0.isRationalPolyhedral c0.salient
  let c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x :=
    ⟨c0.V, c0.q, c0.b', c0.n, c0.z, c0.i, c0.isSNCChart, c0.N, τ, hrp.1, hrp.2, c0.φ,
      c0.mapsTo.mono_left (SetLike.coe_subset_coe.mpr hτσ), c0.surjective, W, p, hp, w, hpx,
      hpb, hvar, cc, hcc, hccsnd, hpre⟩
  have hne := c.apply_ne_zero_of_isRayOf hsupp hzl
  have hsub := c.subsingleton_support_apply_of_isRayOf hdim hzl
  have hone := c.exists_apply_eq_one_of_isRayOf hred' hzl
  have hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
      TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) =
        Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
      ∃ j : Fin c.n, c.φ v = Pi.single j 1 := by
    intro ρ v hρ hv hρv
    obtain ⟨j, hj⟩ := hone ρ v hρ hv hρv (hne ρ v hρ hρv)
    refine ⟨j, ?_⟩
    funext l
    by_cases hl : l = j
    · subst hl; simp [hj]
    · rw [Pi.single_eq_of_ne hl]
      by_contra h0
      exact hl (hsub ρ v hρ hρv h0 (by simp [hj]))
  have hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ c.φ := by
    refine ⟨⟨fun ρ hρ v hv hρv => ?_, fun j => ?_⟩, fun ρ hρ v hv hρv => hray ρ v hρ hv hρv⟩
    · obtain ⟨j, hj⟩ := hray ρ v hρ hv hρv
      exact ⟨j, 1, one_pos, hj⟩
    · obtain ⟨ρ, v, hρ, hv, hρv, hpos⟩ := c.exists_isRayOf_zero_lt_apply j
      obtain ⟨j', hj'⟩ := hray ρ v hρ hv hρv
      have : j' = j := by
        by_contra hne'
        rw [hj', Pi.single_eq_of_ne (Ne.symm hne')] at hpos
        exact lt_irrefl _ hpos
      subst this
      exact ⟨ρ, v, hρ, hv, hρv, 1, one_pos, hj'⟩
  exact ⟨⟨c.V, c.q, c.b', c.n, c.z, c.i, c.isSNCChart, c.N, c.σ, c.isRationalPolyhedral,
    c.salient, c.φ, c.mapsTo, hws, c.W, c.p, c.etale_p, c.w, c.fst_apply, c.snd_apply,
    c.isVariety, c.c, c.etale_c, c.c_snd⟩⟩

end MMP
