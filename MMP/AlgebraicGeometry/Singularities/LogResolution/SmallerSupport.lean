module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward

/-!
# A log resolution resolves every divisor with smaller support

Let `μ : Y ⟶ X` be a log resolution of an `ℝ`-divisor `B` on `X`, and let `G` be an `ℝ`-divisor
on `X` with `Supp G ⊆ Supp B`. Then `μ` is a log resolution of `G`: the conditions on `μ` alone
(projective, birational, `Y` a non-singular variety) are unchanged, and `μ^*G` and `except(μ)`
have jointly simple normal crossing support because every component of `μ^*G` is either
exceptional or the strict transform of a component of `B`.

## Main results

* `IsLogResolution.of_supp_le`: a log resolution of `B` is a log resolution of every `ℝ`-divisor
  `G` with `Supp G ⊆ Supp B`.

## Implementation notes

* `Supp G ⊆ Supp B` is read on Weil divisors, as in `IsLogResolution.hasJointSNCSupport_snoc`:
  `wB` and `wG` are the Weil `ℝ`-divisors of `B` and `G` (`IsWeilRDivisorOf`), and the inclusion
  is of their supports as closed subsets of `X`.
* Lazarsfeld assumes `X` a smooth variety and `B` effective. Neither is used: it suffices that `X`
  be integral (so that every Cartier divisor pulls back along the dominant morphism `μ`) and
  locally Noetherian (so that orders along prime divisors are defined), and `B` may be any
  `ℝ`-divisor.

## References

* [Lazarsfeld, *Positivity in algebraic geometry II*, Def. 9.1.10][lazarsfeld2004]
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct

namespace MMP.Intersection

open MMP.Mori (RDivisor)

/-- Every `ℝ`-divisor on a Noetherian integral scheme has a Weil divisor. -/
private theorem exists_isWeilRDivisorOf_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [NoetherianSpace X] (D : RCartierDivisor X) :
    ∃ w, IsWeilRDivisorOf D w := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose wA hwA using fun i => exists_isWeilDivisorOfCartier (A i)
  exact ⟨_, m, c, A, wA, hA, hwA, rfl⟩

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

/-- Along a dominant morphism of Noetherian integral schemes, every `ℝ`-divisor has the Weil
divisor of a pull-back. -/
private theorem exists_isWeilPullback_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X'] [NoetherianSpace X']
    (μ : X' ⟶ X) [IsDominant μ] (D : RCartierDivisor X) : ∃ F, IsWeilPullback μ D F := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose A' hA' using fun i => exists_isPullback (pullbackCondition_of_isDominant_aux μ (A i))
  obtain ⟨F, hF⟩ := exists_isWeilRDivisorOf_aux (∑ i, A' i ⊗ₜ c i)
  exact ⟨F, m, c, A, _, ⟨hA, fun i => pullbackCondition_of_isDominant_aux μ (A i), A', rfl, hA'⟩,
    hF⟩

/-- **A log resolution of `B` is a log resolution of every `ℝ`-divisor `G` with
`Supp G ⊆ Supp B`.** Supports are those of the Weil divisors `wB` of `B` and `wG` of `G`. -/
@[mmp "lem_ami_log_resolution_subsupport"]
public theorem IsLogResolution.of_supp_le {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {k : Type u} [Field k] {sX : X ⟶ Spec (.of k)} {B G : RCartierDivisor X} {wB wG : RDivisor X}
    {μ : Y ⟶ X} (hμ : IsLogResolution sX B μ) (hB : IsWeilRDivisorOf B wB)
    (hG : IsWeilRDivisorOf G wG) (hGB : wG.supp ≤ wB.supp) : IsLogResolution sX G μ := by
  classical
  have hlog := hμ
  obtain ⟨hproj, hbir, hvar, hsm, FB, E, hFB, hE, -⟩ := hμ
  have : LocallyOfFiniteType (μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (f := μ ≫ sX)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  have : IsNoetherian Y := {}
  have : IsDominant μ := hbir.isDominant
  obtain ⟨F, hF⟩ := exists_isWeilPullback_aux μ G
  have h := hlog.hasJointSNCSupport_snoc hB (G := ![G]) (wG := ![wG])
    (fun _ => by simpa using hG) (fun _ => by simpa using hGB)
    (F := ![F]) (fun _ => by simpa using hF) hE
  refine ⟨hproj, hbir, hvar, hsm, F, E, hF, hE, ?_⟩
  convert h using 1
  ext i : 1
  fin_cases i <;> rfl

end MMP.Intersection
