module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension

/-!
# Irreducible components of a product of irreducible schemes over a field

Let `k` be a field and let `Z 0, …, Z (s - 1)` be irreducible schemes locally of finite type over
`k`. Every irreducible component of the product `Z 0 ×_k ⋯ ×_k Z (s - 1)` has dimension
`dim Z 0 + ⋯ + dim Z (s - 1)`.

The local dimension of the product at any point is the sum of the local dimensions of the
factors at its images, and on an irreducible scheme locally of finite type over `k` the local
dimension is the dimension at every point. So the product has local dimension
`∑ i, dim Z i` everywhere. At the generic point of an irreducible component `C` the local
dimension is the largest dimension of a component through that point, and `C` is the only such
component; hence `dim C = ∑ i, dim Z i`.

## Main results

* `topologicalKrullDim_eq_sum_of_mem_irreducibleComponents_widePullback`: every irreducible
  component of the product has dimension `∑ i, dim Z i`.

## Implementation notes

* The product `Z 0 ×_k ⋯ ×_k Z (s - 1)` is the wide pullback
  `Limits.widePullback (Spec k) Z g` of the structure morphisms `g i : Z i ⟶ Spec k`. The case
  `s = 0` is allowed: the product is then `Spec k`, of dimension `0`.
* Dimensions are topological Krull dimensions, in `WithBot ℕ∞`; no finiteness of the dimensions
  is assumed.
* The factors are only assumed locally of finite type over `k`, rather than of finite type.

## References

* [Stacks Project, Tag 0B2M](https://stacks.math.columbia.edu/tag/0B2M)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Dimension of products over a field.** Let `k` be a field and `g i : Z i ⟶ Spec k`
(`i : Fin s`) irreducible schemes locally of finite type over `k`. Every irreducible component
of the fibre product `Z 0 ×_k ⋯ ×_k Z (s - 1)` has dimension `∑ i, dim Z i`. -/
@[mmp "lem_msp_stacks_product_dimension"]
public theorem topologicalKrullDim_eq_sum_of_mem_irreducibleComponents_widePullback
    {k : Type u} [Field k] {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ Spec (.of k))
    [∀ i, LocallyOfFiniteType (g i)] [∀ i, IrreducibleSpace (Z i)]
    {C : Set (widePullback (Spec (.of k)) Z g : Scheme.{u})}
    (hC : C ∈ irreducibleComponents (widePullback (Spec (.of k)) Z g : Scheme.{u})) :
    topologicalKrullDim C = ∑ i, topologicalKrullDim (Z i) := by
  suffices key : ∀ (s : ℕ) (Z : Fin s → Scheme.{u}) (g : ∀ i, Z i ⟶ Spec (.of k)),
      (∀ i, LocallyOfFiniteType (g i)) → (∀ i, IrreducibleSpace (Z i)) →
      LocallyOfFiniteType (WidePullback.base g) ∧
        ∀ z, topologicalKrullDimAt (widePullback (Spec (.of k)) Z g : Scheme.{u}) z =
          ∑ i, topologicalKrullDim (Z i) by
    obtain ⟨hlft, hdim⟩ := key s Z g inferInstance inferInstance
    have hηC : IsGenericPoint hC.1.genericPoint C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have honly : ∀ V ∈ irreducibleComponents (widePullback (Spec (.of k)) Z g : Scheme.{u}),
        hC.1.genericPoint ∈ V → V = C := by
      intro V hV hηV
      have hCV : C ⊆ V := hηC ▸ closure_minimal (Set.singleton_subset_iff.mpr hηV)
        (isClosed_of_mem_irreducibleComponents V hV)
      exact (hCV.antisymm (hC.2 hV.1 hCV)).symm
    rw [← hdim hC.1.genericPoint, topologicalKrullDimAt_eq_iSup_irreducibleComponents k _
      (WidePullback.base g) hC.1.genericPoint]
    refine le_antisymm (le_iSup_of_le C (le_iSup_of_le ⟨hC, hηC.mem⟩ le_rfl))
      (iSup_le fun V ↦ iSup_le fun hV ↦ by rw [honly V hV.1 hV.2])
  intro s
  induction s with
  | zero =>
    intro Z g _ _
    haveI : IsIso (WidePullback.base g) :=
      ⟨⟨WidePullback.lift (𝟙 _) (fun i => i.elim0) (fun i => i.elim0), by
        refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
        simp, by simp⟩⟩
    refine ⟨inferInstance, fun z => ?_⟩
    rw [← (WidePullback.base g).isOpenEmbedding.topologicalKrullDimAt_eq z,
      ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k (Spec (.of k)) (𝟙 _)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← ringKrullDim_eq_zero_of_field k]
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k
  | succ n ih =>
    intro Z g hg hi
    let tail : widePullback (Spec (.of k)) Z g ⟶
        widePullback (Spec (.of k)) (fun i : Fin n => Z i.succ) (fun i => g i.succ) :=
      WidePullback.lift (WidePullback.base g) (fun i => WidePullback.π g i.succ)
        (fun i => WidePullback.π_arrow g i.succ)
    have tail_π (i : Fin n) :
        tail ≫ WidePullback.π (fun i : Fin n => g i.succ) i = WidePullback.π g i.succ :=
      WidePullback.lift_π _ _ _ _ i
    have tail_base :
        tail ≫ WidePullback.base (fun i : Fin n => g i.succ) = WidePullback.base g :=
      WidePullback.lift_base _ _ _ _
    have hP : IsPullback (WidePullback.π g 0) tail (g 0)
        (WidePullback.base (fun i : Fin n => g i.succ)) := by
      refine IsPullback.of_isLimit
        (c := PullbackCone.mk (WidePullback.π g 0) tail (by simp [tail_base])) ?_
      refine PullbackCone.IsLimit.mk _ (fun c => WidePullback.lift (c.fst ≫ g 0)
        (Fin.cases (motive := fun j => c.pt ⟶ Z j) c.fst
          (fun i => c.snd ≫ WidePullback.π _ i)) ?_) ?_ ?_ ?_
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [c.condition]
      · intro c; simp
      · intro c
        refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
        · simp [tail_π]
        · rw [Category.assoc, tail_base, WidePullback.lift_base, c.condition]
      · intro c m h1 h2
        refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
        · refine Fin.cases ?_ (fun i => ?_) j
          · simpa using h1
          · simp [← h2, tail_π]
        · simp [← h1]
    obtain ⟨hlft, hdim⟩ := ih _ _ (fun i => hg i.succ) (fun i => hi i.succ)
    haveI := hg 0
    haveI := hi 0
    haveI : LocallyOfFiniteType tail :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hP (hg 0)
    refine ⟨?_, fun z => ?_⟩
    · rw [← tail_base]
      infer_instance
    · rw [← hP.isoPullback.hom.isOpenEmbedding.topologicalKrullDimAt_eq z,
        topologicalKrullDimAt_pullback k (g 0) (WidePullback.base _),
        ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k (Z 0) (g 0), hdim,
        Fin.sum_univ_succ]

end MMP
