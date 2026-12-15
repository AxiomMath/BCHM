module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Boundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Discriminant
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.WeaklySemistable
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.NormalProjective
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreComponentPrime
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.VerticalPrimeFibreComponent
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.BoundaryLeDiscriminant
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.BoundaryLeDiscriminant
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerCanonicalCoefficients
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.CohenMacaulay.FinitePushforward
public import MMP.AlgebraicGeometry.Curves.GenusOneDifferentialCharacter
public import MMP.AlgebraicGeometry.CycleMap.Stacks.Pushforward
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.SurfaceContractionNullFace
public import MMP.AlgebraicGeometry.Morphisms.Smooth.ClosedFibreParameters
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.WeakSequenceLengthBound
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullback
public import MMP.AlgebraicGeometry.Vanishing.SncTorsionFreeness
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationDominant
public import MMP.AlgebraicGeometry.Morphisms.Flat.NormalDescent
public import MMP.RingTheory.RegularLocalRing.QuotientParameters
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularStalk
public import MMP.Analysis.Convex.RationalCone.HullBasisSalient
public import MMP.AlgebraicGeometry.Geometrically.ReducedPerfectField

/-!
# An extremal component over every prime divisor of the base of a fibre power

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with
normalized data `(b, φ, D)`, and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model
of `f`, with boundary `B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)` and discriminant `B_T`
(that of the induced fibration `f_T : (X_T, B_{X_T}) → T`). Let `V^{(s)} = V ×_T ⋯ ×_T V` be the
`s`-th fibre power, `s ≥ 1`, with structure morphism `h^{(s)} : V^{(s)} → T` and boundary
`B^{(s)} = ∑ᵢ (B_V)^{[i]}`.

For every prime divisor `P` of `T` there is a prime divisor `Q^♮` of `V^{(s)}` with
`h^{(s)}(Q^♮) = P`, `coeff_{Q^♮}((h^{(s)})^* P) = 1` and
`coeff_{Q^♮}(s (h^{(s)})^* B_T - B^{(s)}) = 0`.

The proof picks `Q` over `P` on `V` with `coeff_Q(B_V) = coeff_P(B_T)`, and takes for `Q^♮` the
closure of the generic point of an irreducible component of `Q_κ ×_κ ⋯ ×_κ Q_κ`, where `Q_κ` is
the component of the fibre of `h` over `η_P` with generic point `η_Q`; every projection `p_i`
maps the generic point of `Q^♮` to `η_Q` and is smooth there.

## Main results

* `Flips.IsSemistableRootModel.exists_mem_primesOver_widePullback_base`: the prime divisor `Q^♮` of
  `V^{(s)}` over `P`.

## Implementation notes

* The statement is over `ℂ`. The choice of `Q` rests on the computation of `coeff_P(B_T)` as the
  largest `coeff_Q(B_V)`, `Q` over `P`
  (`Flips.IsSemistableRootModel.isGreatest_coeff_crepantBoundary_discriminant`), whose lower bound
  is the log canonicity of the boundary of a toroidal embedding, known over `ℂ`.
* The fibre power is `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, with
  `h^{(s)} = Limits.WidePullback.base`; `s ≥ 1` is `[NeZero s]`.
* `h^{(s)}(Q^♮) = P` is membership in `Mori.PrimeDivisor.primesOver`.
* The discriminant `B_T` is a real formal sum over the prime divisors of `T`,
  `Flips.discriminant (ν_X ≫ s_X) f_T n K_{X_T} B_{X_T}` with `K_{X_T} = div_{X_T}(ν_X^* Ω)`. The
  pull-backs `(h^{(s)})^* P` and `(h^{(s)})^* B_T` of formal sums are `Mori.formalSumPullback`,
  whose coefficient at a prime divisor `Q'` over a prime divisor `P'` is
  `ord_{Q'}((h^{(s)})^* u_{P'})` times the coefficient at `P'`, for a uniformizer `u_{P'}` at `P'`.
  The coefficient of the `ℚ`-divisor `B^{(s)}` is cast to `ℝ`.
* The boundary `B^{(s)}` is `Flips.fibrePowerBoundary` for `p = ρ ≫ π`, and `hB` says that
  `K_X + B` is `ℚ`-Cartier. The instance arguments on `V`, on `V^{(s)}` (integral, locally
  Noetherian) and on `h^{(s)}` (dominant), the dominance of `ρ ≫ π`, the finite type of `V` over
  `ℂ` and the finite presentation of `h` are those needed to form `B^{(s)}` and the pull-backs; all
  hold for a genuine model, since `V^{(s)}` is a normal projective variety and `h^{(s)}` is
  surjective.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace MMP.Flips

open MMP.Mori

namespace ExtremalAux

/-- Two rational functions with order one along `P` have the same order along a prime divisor
over `P` after pull-back. -/
private theorem ord_functionFieldMap_eq_of_ord_eq_one {W T : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (g : W ⟶ T) [IsDominant g] (P : Mori.PrimeDivisor T) (Γ : Mori.PrimeDivisor W)
    (hΓ : g Γ.genericPoint = P.genericPoint) {u v : T.functionField}
    (hu : T.ord u P.genericPoint = 1) (hv : T.ord v P.genericPoint = 1) :
    W.ord (functionFieldMap g u) Γ.genericPoint = W.ord (functionFieldMap g v) Γ.genericPoint := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hu
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hv
  have hw0 : u / v ≠ 0 := div_ne_zero hu0 hv0
  obtain ⟨a, ha⟩ := RelFormAux.exists_unit_algebraMap_eq (g Γ.genericPoint) (u / v) hw0
    (fun E hE => by
      rw [hΓ] at hE
      have hEP : P = E :=
        MMP.IsWeaklySemistableWithReducedFibres.eq_of_genericPoint_mem_support_aux hE
      subst hEP
      have h2 := Scheme.ord_mul (x := P.genericPoint) hw0 hv0
      rw [div_mul_cancel₀ _ hv0, hu, hv] at h2
      omega)
  have hu_eq : u = algebraMap (T.presheaf.stalk (g Γ.genericPoint)) T.functionField (a : _) * v := by
    rw [ha]; field_simp
  have hfa : functionFieldMap g (algebraMap (T.presheaf.stalk (g Γ.genericPoint))
      T.functionField (a : _)) ≠ 0 := by
    rw [functionFieldMap_algebraMap_stalk]
    exact (a.isUnit.map _).map _ |>.ne_zero
  have hfv : functionFieldMap g v ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap g).injective).mpr hv0
  have hord : W.ord (functionFieldMap g (algebraMap (T.presheaf.stalk (g Γ.genericPoint))
      T.functionField (a : _))) Γ.genericPoint = 0 := by
    rw [functionFieldMap_algebraMap_stalk]
    exact Γ.ord_algebraMap_of_isUnit (a.isUnit.map _)
  rw [hu_eq, map_mul, Scheme.ord_mul hfa hfv, hord, zero_add]

/-- A uniformizer along `P` (the one used by `formalSumPullback`). -/
private theorem ord_epsilon_eq_one {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

/-- Over a weakly semistable morphism, a uniformizer along `P` pulls back to a uniformizer
along every prime divisor over `P`. -/
private theorem ord_functionFieldMap_epsilon_eq_one {k : Type u} [Field k] {W T : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {g : W ⟶ T} [IsDominant g]
    (hh : IsWeaklySemistableWithReducedFibres sT DT g) (P : Mori.PrimeDivisor T)
    {Γ : Mori.PrimeDivisor W} (hΓ : Γ ∈ PrimeDivisor.primesOver g P) :
    W.ord (functionFieldMap g
      (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
      Γ.genericPoint = 1 := by
  classical
  obtain ⟨hB, hpb⟩ := hh.exists_isPullback_single_sum_primesOver P
  have hcart := MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme
    hh.isSNCPair.isSmoothScheme P
  have hΓt : g Γ.genericPoint = P.genericPoint :=
    MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hΓ
  obtain ⟨U, hU, ψ, hψ⟩ := hcart (g Γ.genericPoint)
  have h1 := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' g hpb hψ Γ hU
  have hcoeff : DivisorWithCoeffs.coeff
      (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ) : Divisor W) Γ = 1 := by
    show (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ)) Γ = _
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset]
    rw [if_pos hΓ]
  rw [hcoeff] at h1
  have hordP : T.ord (rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T))
      P.genericPoint = 1 := by
    have := hψ P ⟨P.genericPoint,
      MMP.IsWeaklySemistableWithReducedFibres.genericPoint_mem_support_aux P, hΓt ▸ hU⟩
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      at this
    rw [← this]
    show (Finsupp.single P (1 : ℤ)) P = 1
    simp
  have := ord_functionFieldMap_eq_of_ord_eq_one g P Γ hΓt hordP (ord_epsilon_eq_one P)
  rw [← this]
  exact_mod_cast h1.symm

/-- A point of `V` specializing to the generic point of a prime divisor `Q` and lying over the
same point of a base in which that point is not generic is that generic point, for flat `h`. -/
private theorem eq_genericPoint_of_specializes_of_map_eq {V T : Scheme.{u}} [IrreducibleSpace T]
    (h : V ⟶ T) (hgen : GeneralizingMap h) (Q : Mori.PrimeDivisor V)
    (hne : h Q.genericPoint ≠ genericPoint T) {y : V} (hy : y ⤳ Q.genericPoint)
    (hyt : h y = h Q.genericPoint) : y = Q.genericPoint := by
  have hQ1 : Order.coheight Q.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint Q
  by_contra hne'
  have hlt : Q.genericPoint < y :=
    lt_of_le_not_ge (show Q.genericPoint ≤ y from hy) (fun h' => hne' (by
      have : Q.genericPoint ⤳ y := h'
      exact (hy.antisymm this).eq))
  have hgt : _root_.genericPoint T ⤳ h y :=
    (genericPoint_spec T).specializes (Set.mem_univ _)
  obtain ⟨y1, hy1, hy1t⟩ := hgen hgt
  have hlt2 : y < y1 := lt_of_le_not_ge (show y ≤ y1 from hy1) (fun h' => by
    have : y ⤳ y1 := h'
    have h3 : y1 = y := (hy1.antisymm this).eq
    apply hne
    rw [← hyt, ← h3, hy1t])
  have e1 := Order.coheight_add_one_le hlt
  have e2 := Order.coheight_add_one_le hlt2
  rw [hQ1] at e1
  have e3 := add_le_add_left e2 1
  have h5 : Order.coheight y1 + 1 + 1 ≤ 1 := e3.trans e1
  have h6 : (2 : ℕ∞) ≤ Order.coheight y1 + 1 + 1 := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ _ := by gcongr; exact bot_le
  have := h6.trans h5
  norm_num at this

/-- A point of the fibre power all of whose projections are a given point of `V`. -/
private theorem exists_point_proj_eq {V T : Scheme.{u}} (h : V ⟶ T) (s : ℕ) (x : V) :
    ∃ y : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      (∀ i, WidePullback.π (fun _ : Fin s => h) i y = x) ∧
        WidePullback.base (fun _ : Fin s => h) y = h x := by
  let j := V.fromSpecResidueField x
  let l : Spec (V.residueField x) ⟶ widePullback T (fun _ : Fin s => V) (fun _ => h) :=
    WidePullback.lift (j ≫ h) (fun _ => j) (fun _ => rfl)
  let p : Spec (V.residueField x) := IsLocalRing.closedPoint (V.residueField x)
  refine ⟨l p, fun i => ?_, ?_⟩
  · have := congrArg (fun f => f p) (WidePullback.lift_π (fun _ : Fin s => h) (j ≫ h)
      (fun _ => j) (fun _ => rfl) i)
    exact this.trans (Scheme.fromSpecResidueField_apply x p)
  · have := congrArg (fun f => f p) (WidePullback.lift_base (fun _ : Fin s => h) (j ≫ h)
      (fun _ => j) (fun _ => rfl))
    exact this.trans (congrArg h (Scheme.fromSpecResidueField_apply x p))

/-- **A prime divisor of the fibre power through the generic point of `Q` in every factor.**
If `Q` lies over `P`, there is a prime divisor `Γ` of the fibre power over `P` whose generic point
projects to the generic point of `Q` in every factor. -/
private theorem exists_primesOver_proj_eq {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (s : ℕ)
    (hs : IsWeaklySemistableWithReducedFibres sT DT (WidePullback.base (fun _ : Fin s => h)))
    (P : Mori.PrimeDivisor T) {Q : Mori.PrimeDivisor V} (hQ : Q ∈ PrimeDivisor.primesOver h P) :
    ∃ Γ ∈ PrimeDivisor.primesOver (WidePullback.base (fun _ : Fin s => h)) P,
      ∀ i, WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint = Q.genericPoint := by
  classical
  haveI : Flat h := hh.flat
  haveI : IsIntegral T := hh.isSNCPair.isVariety.toIsIntegral
  have hQt : h Q.genericPoint = P.genericPoint :=
    MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hQ
  have hne : h Q.genericPoint ≠ genericPoint T := by
    intro heq
    refine MMP.IsWeaklySemistableWithReducedFibres.support_ne_univ_aux P ?_
    have hQt' : h Q.genericPoint = AlgebraicGeometry.PrimeDivisor.genericPoint P := hQt
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint, ← hQt', heq]
    exact (genericPoint_spec T).def
  obtain ⟨y, hyπ, hyb⟩ := exists_point_proj_eq h s Q.genericPoint
  have hyg : WidePullback.base (fun _ : Fin s => h) y = P.genericPoint := by rw [hyb, hQt]
  have hy : y ∈ Set.range ((WidePullback.base (fun _ : Fin s => h)).fiberι P.genericPoint) := by
    rw [Scheme.Hom.range_fiberι]; exact hyg
  obtain ⟨z0, hz0⟩ := hy
  have hZmem := irreducibleComponent_mem_irreducibleComponents z0
  have hZirr : IsIrreducible (irreducibleComponent z0) := hZmem.1
  have hZcl : IsClosed (irreducibleComponent z0) := isClosed_of_mem_irreducibleComponents _ hZmem
  have hgp := hZirr.isGenericPoint_genericPoint_closure
  rw [hZcl.closure_eq] at hgp
  have hzc : closure {hZirr.genericPoint} = irreducibleComponent z0 := hgp.def
  have hcomp : closure {hZirr.genericPoint} ∈
      irreducibleComponents ((WidePullback.base (fun _ : Fin s => h)).fiber P.genericPoint) := by
    rw [hzc]; exact hZmem
  obtain ⟨Γ, hΓ, hΓs⟩ :=
    MMP.IsWeaklySemistableWithReducedFibres.exists_mem_primesOver_support_eq_closure hs P hcomp
  refine ⟨Γ, hΓ, ?_⟩
  have hΓη : Γ.genericPoint =
      (WidePullback.base (fun _ : Fin s => h)).fiberι P.genericPoint hZirr.genericPoint := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint] at hΓs
    exact ((inseparable_iff_closure_eq.mpr hΓs)).eq
  have hsp : Γ.genericPoint ⤳ y := by
    rw [hΓη, ← hz0]
    refine Specializes.map ?_ ((WidePullback.base (fun _ : Fin s => h)).fiberι _).continuous
    rw [specializes_iff_mem_closure, hzc]
    exact mem_irreducibleComponent
  intro i
  refine eq_genericPoint_of_specializes_of_map_eq h (Flat.generalizingMap h) Q hne ?_ ?_
  · rw [← hyπ i]
    exact hsp.map (WidePullback.π (fun _ : Fin s => h) i).continuous
  · have e1 : h (WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint) =
        WidePullback.base (fun _ : Fin s => h) Γ.genericPoint :=
      congrArg (fun f => f Γ.genericPoint) (WidePullback.π_arrow (fun _ : Fin s => h) i)
    rw [e1, hQt]
    exact MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hΓ

/-- Every `ℚ`-divisor has an integral multiple. -/
private theorem exists_nsmul_eq_toQDivisor {X : Scheme.{u}} (G : QDivisor X) :
    ∃ m : ℕ, 0 < m ∧ ∃ K : Divisor X, Divisor.toQDivisor K = (m : ℤ) • G := by
  classical
  set m : ℕ := ∏ E ∈ G.support, (G E).den
  have hint : ∀ E, ∃ n : ℤ, ((m : ℤ) • G).coeff E = n := by
    intro E
    by_cases hE : E ∈ G.support
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun E => (G E).den) hE
      refine ⟨(c : ℤ) * (G E).num, ?_⟩
      rw [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, DivisorWithCoeffs.coeff_apply]
      have h1 : ((G E).den : ℚ) * G E = (G E).num := Rat.den_mul_eq_num _
      have h2 : (m : ℚ) = ((G E).den : ℚ) * c := by exact_mod_cast hc
      push_cast
      rw [h2, ← h1]
      ring
    · refine ⟨0, ?_⟩
      rw [Finsupp.notMem_support_iff] at hE
      simp [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_apply, hE]
  have hmpos : 0 < m := Finset.prod_pos fun E _ => (G E).den_pos
  obtain ⟨D', hD'⟩ := (QDivisor.mem_range_toQDivisor_iff _).2 hint
  exact ⟨m, hmpos, D', hD'⟩

/-- The pull-back of an integral multiple of a `ℚ`-divisor is the multiple of the pull-back. -/
private theorem qIsPullback_nsmul {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : QDivisor Y}
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (h : B.IsPullback f hB B') (m : ℕ) (hm : 0 < m)
    (hBm : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ ((m : ℤ) • B).supp) :
    ((m : ℤ) • B).IsPullback f hBm ((m : ℤ) • B') := by
  intro m' hm' D hD hDc
  obtain ⟨D', hD', hp⟩ := h (m' * m) (Nat.mul_pos hm' hm) D
    (by rw [hD, smul_smul, Nat.cast_mul]) hDc
  exact ⟨D', by rw [hD', smul_smul, Nat.cast_mul], hp⟩

/-- Restriction to an open subscheme is compatible with integral multiples. -/
private theorem restrictOpen_zsmul {R : Type*} [AddCommGroup R] {X : Scheme.{u}} (U : X.Opens)
    (m : ℤ) (D : DivisorWithCoeffs R X) :
    (m • D).restrictOpen U = m • D.restrictOpen U := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen]

/-- The pull-back of a formal sum at a prime divisor over `P`. -/
private theorem formalSumPullback_apply_of_map_eq {R : Type*} [AddCommGroup R] {W T : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsIntegral W] [IsLocallyNoetherian W]
    (g : W ⟶ T) [IsDominant g] (F : Mori.PrimeDivisor T → R) (P : Mori.PrimeDivisor T)
    (Γ : Mori.PrimeDivisor W) (hΓ : g Γ.genericPoint = P.genericPoint) :
    formalSumPullback g F Γ =
      W.ord (functionFieldMap g
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Γ.genericPoint • F P := by
  have hc : Order.coheight (g Γ.genericPoint) = 1 := by
    rw [hΓ]; exact P.coheight_genericPoint
  have hPP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans hΓ)
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos hc]
  rw [hPP]

/-- The projections of a fibre power are dominant: they have a section, the diagonal. -/
private theorem isDominant_π {T V : Scheme.{u}} (h : V ⟶ T) (s : ℕ) (i : Fin s) :
    IsDominant (WidePullback.π (fun _ : Fin s => h) i) := by
  let l : V ⟶ widePullback T (fun _ : Fin s => V) (fun _ => h) :=
    WidePullback.lift h (fun _ => 𝟙 V) (fun _ => Category.id_comp h)
  have hl : l ≫ WidePullback.π (fun _ : Fin s => h) i = 𝟙 V :=
    WidePullback.lift_π (fun _ : Fin s => h) h (fun _ => 𝟙 V) (fun _ => Category.id_comp h) i
  have hsurj : Function.Surjective (WidePullback.π (fun _ : Fin s => h) i) := fun v =>
    ⟨l v, congrArg (fun f => f v) hl⟩
  exact ⟨hsurj.denseRange⟩

section FibrePower

variable {T V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [CompactSpace V] (h : V ⟶ T) [LocallyOfFinitePresentation h] {s : ℕ}
  [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
  [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
  [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
  [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
  (i : Fin s) [IsDominant (WidePullback.π (fun _ : Fin s => h) i)]

/-- `pᵢ` maps generic points of components of `V^{(s)}_∘` to generic points of `V^sm`. -/
private theorem isGen_fpMap (Z : irreducibleComponents (fpOpen h s).toScheme) :
    IsGen (fpMap h i (componentGenericPoint _ Z)) := by
  set π := WidePullback.π (fun _ : Fin s => h) i with hπ
  refine IsGen.of_ι h.smoothLocus ?_
  have e : h.smoothLocus.ι (fpMap h i (componentGenericPoint _ Z)) =
      π ((fpOpen h s).ι (componentGenericPoint _ Z)) :=
    congrArg (fun f => f (componentGenericPoint _ Z)) (fpMap_comp_ι h i)
  rw [e]
  have h1 : IsGen ((fpOpen h s).ι (componentGenericPoint _ Z)) :=
    IsGen.ι (fpOpen h s) (isGen_componentGenericPoint Z)
  rw [LocCoeffAux.isGen_eq_genericPoint h1, map_genericPoint_of_isDominant π]
  exact isGen_genericPoint

/-- The coefficient of `fibrePowerPullback` is homogeneous for integral multiples. -/
private theorem coeff_fibrePowerPullback_nsmul
    (hSc : ∀ D : Divisor h.smoothLocus.toScheme, D.IsCartier) (G : QDivisor V) (m : ℕ)
    (hm : 0 < m) (Γ : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hΓ : Γ.genericPoint ∈ fpOpen h s) :
    (fibrePowerPullback h i ((m : ℤ) • G)).coeff Γ = m * (fibrePowerPullback h i G).coeff Γ := by
  classical
  haveI : CompactSpace (fpOpen h s) := compactSpace_of_opens _
  haveI : CompactSpace (fpOpen h s).toScheme := compactSpace_of_opens (fpOpen h s)
  haveI : CompactSpace h.smoothLocus := compactSpace_of_opens _
  haveI : CompactSpace h.smoothLocus.toScheme := compactSpace_of_opens h.smoothLocus
  obtain ⟨Q₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (fpOpen h s).ι Γ).2
    (by rw [Scheme.Opens.range_ι]; exact hΓ)
  have hSq := isQCartier_of_forall_isCartier hSc
  have hsupp : ∀ (G : QDivisor V) (Z : irreducibleComponents (fpOpen h s).toScheme),
      fpMap h i (componentGenericPoint _ Z) ∉ (G.restrictOpen h.smoothLocus).supp :=
    fun G Z => (isGen_fpMap h i Z).notMem_supp _
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
    fibrePowerPullback_apply h i _ (hSq _) (hsupp _) Q₀,
    fibrePowerPullback_apply h i G (hSq _) (hsupp G) Q₀]
  have e : ((m : ℤ) • G).restrictOpen h.smoothLocus = (m : ℤ) • G.restrictOpen h.smoothLocus :=
    restrictOpen_zsmul h.smoothLocus m G
  have P1 := QDivisor.isPullback_pullback (f := fpMap h i) (hSq (G.restrictOpen h.smoothLocus))
    (hsupp G)
  have P2 := qIsPullback_nsmul P1 m hm (fun Z => by
    rw [QDivisor.supp_zsmul (by exact_mod_cast hm.ne')]; exact hsupp G Z)
  have P3 := qIsPullback_of_eq e.symm (hB₂ := hsupp ((m : ℤ) • G)) P2
  rw [P3.pullback_eq (hSq _)]
  simp

/-- **The coefficient of the `i`-th pull-back along a prime divisor through the generic point of
`Q`.** If `a` is a uniformizer along `Q` whose pull-back along `pᵢ` is a uniformizer along `Γ`,
the coefficient of `fibrePowerPullback h i G` at `Γ` is the coefficient of `G` at `Q`. -/
private theorem coeff_fibrePowerPullback_eq_coeff
    (hSc : ∀ D : Divisor h.smoothLocus.toScheme, D.IsCartier) (G : QDivisor V)
    (a : V.functionField) (Q : Mori.PrimeDivisor V)
    (Γ : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)))
    (hΓ : Γ.genericPoint ∈ fpOpen h s)
    (hQΓ : WidePullback.π (fun _ : Fin s => h) i Γ.genericPoint = Q.genericPoint)
    (haQ : V.ord a Q.genericPoint = 1)
    (haΓ : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}).ord
      (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) a) Γ.genericPoint = 1) :
    (fibrePowerPullback h i G).coeff Γ = G.coeff Q := by
  obtain ⟨m, hm, K, hK⟩ := exists_nsmul_eq_toQDivisor G
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at haQ
  have hfa0 : functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) a ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap (WidePullback.π (fun _ : Fin s => h) i)).injective).mpr
      ha0
  have h1 := LocCoeffAux.coeff_fibrePowerPullback_toQDivisor_eq_ord h i hSc K (a ^ (K.coeff Q))
    (zpow_ne_zero _ ha0) Γ hΓ (fun E hE => by
      rw [hQΓ] at hE
      have hmem : Q.genericPoint ∈ E.support := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
        exact specializes_iff_mem_closure.mp hE
      obtain rfl :=
        MMP.IsWeaklySemistableWithReducedFibres.eq_of_genericPoint_mem_support_aux hmem
      rw [MMP.Mori.ord_zpow _ ha0, haQ, mul_one])
  rw [map_zpow₀, MMP.Mori.ord_zpow _ hfa0, haΓ, mul_one, hK,
    coeff_fibrePowerPullback_nsmul h i hSc G m hm Γ hΓ] at h1
  have h2 : (K.coeff Q : ℚ) = m * G.coeff Q := by
    have := congrArg (fun D : QDivisor V => D.coeff Q) hK
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  rw [h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne') h1

end FibrePower

end ExtremalAux

open Classical in
/-- **An extremal component over every prime divisor.** Let `f : (X, B) → Y` be a klt-trivial
fibration of normal projective complex varieties, with normalized data `(b, φ, D)`, and
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f`, with discriminant `B_T`. Let
`V^{(s)} = V ×_T ⋯ ×_T V` (`s ≥ 1`) be the fibre power, `h^{(s)} : V^{(s)} → T` its structure
morphism and `B^{(s)}` its boundary. For every prime divisor `P` of `T` there is a prime divisor
`Q^♮` of `V^{(s)}` with `h^{(s)}(Q^♮) = P`, `coeff_{Q^♮}((h^{(s)})^* P) = 1` and
`coeff_{Q^♮}(s (h^{(s)})^* B_T - B^{(s)}) = 0`. -/
@[mmp "lem_msp_power_extremal_component"]
public theorem IsSemistableRootModel.exists_mem_primesOver_widePullback_base
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of ℂ)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T}
    [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (P : Mori.PrimeDivisor T) :
    ∃ Q ∈ PrimeDivisor.primesOver (WidePullback.base (fun _ : Fin s => h)) P,
      formalSumPullback (R := ℤ) (WidePullback.base (fun _ : Fin s => h)) (Pi.single P 1) Q = 1 ∧
      (s : ℝ) * formalSumPullback (R := ℝ) (WidePullback.base (fun _ : Fin s => h))
          (discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT)
          Q -
        ((fibrePowerBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization) h s).coeff Q : ℝ) = 0 := by
  classical
  haveI := hX
  haveI := hY
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  have hh := hM.isWeaklySemistableWithReducedFibres
  haveI : Flat h := hh.flat
  haveI := hh.surjective
  haveI : IsDominant h := inferInstance
  have hb : 0 < b := hK.2.2.2.2.2.2.1
  have hf := hK.1.isIso_app
  have hs := hM.isWeaklySemistableWithReducedFibres_widePullback_base hf hφ hb s
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa using this
  have hη := hM.geometricallyIntegral_fiberToSpecResidueField hf hφ hb hsplit
  obtain ⟨hNV, -⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf hφ hb s
  haveI : IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h)) := hNV.2
  haveI : CompactSpace T := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := sT) Set.univ isOpen_univ isCompact_univ⟩
  haveI := pbb_compactSpace_widePullback h s
  have hSc := isCartier_smoothLocus hM.isSmoothScheme_T h
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  obtain ⟨Q, hQ, hQeq⟩ := (hM.isGreatest_coeff_crepantBoundary_discriminant hX hY hK hφ hB P).1
  obtain ⟨Γ, hΓ, hΓπ⟩ := ExtremalAux.exists_primesOver_proj_eq hh s hs P hQ
  have hΓt : WidePullback.base (fun _ : Fin s => h) Γ.genericPoint = P.genericPoint :=
    MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hΓ
  have hΓ1 := ExtremalAux.ord_functionFieldMap_epsilon_eq_one hs P hΓ
  have hQ1 := ExtremalAux.ord_functionFieldMap_epsilon_eq_one hh P hQ
  have hcover : Γ.genericPoint ∈ fpOpen h s :=
    hh.mem_iInf_preimage_smoothLocus_of_coheight_le_one hη s (le_of_eq Γ.coheight_genericPoint)
  refine ⟨Γ, hΓ, ?_, ?_⟩
  · rw [ExtremalAux.formalSumPullback_apply_of_map_eq _ _ P Γ hΓt, hΓ1]
    simp
  · rw [ExtremalAux.formalSumPullback_apply_of_map_eq _ _ P Γ hΓt, hΓ1, one_smul]
    have hcoef : ∀ i : Fin s, (fibrePowerPullback h i (crepantBoundary sX Ω B hB (ρ ≫ π))).coeff Γ
        = (crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q := fun i => by
      haveI := ExtremalAux.isDominant_π h s i
      refine ExtremalAux.coeff_fibrePowerPullback_eq_coeff h i hSc _
        (functionFieldMap h
          (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)) Q Γ hcover
        (hΓπ i) hQ1 ?_
      rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply
        (WidePullback.π (fun _ : Fin s => h) i) h,
        LocCoeffAux.functionFieldMap_congr (WidePullback.π_arrow (fun _ : Fin s => h) i)]
      exact hΓ1
    have hsum : (fibrePowerBoundary sX Ω B hB (ρ ≫ π) h s).coeff Γ =
        ∑ i : Fin s, (fibrePowerPullback h i (crepantBoundary sX Ω B hB (ρ ≫ π))).coeff Γ := by
      simp only [fibrePowerBoundary, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    rw [hsum]
    simp only [hcoef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    beta_reduce at hQeq
    rw [← hQeq]
    push_cast
    ring

end MMP.Flips

end
