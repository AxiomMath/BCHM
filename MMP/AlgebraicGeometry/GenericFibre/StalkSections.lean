module

public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.Birational

/-!
# The stalk at the generic point of the push-forward of a divisorial sheaf

Let `π : X ⟶ U` be a morphism from a normal integral Noetherian scheme `X` to an irreducible
scheme `U` with generic point `η`, and let `M` be a divisor on `X`. The sections of
`π_* 𝒪_X(M)` over an open `V ⊆ U` are `𝒪_X(M)(π⁻¹ V) ⊆ 𝒦_X(π⁻¹ V)`, and the stalk
`(π_* 𝒪_X(M))_η`, viewed inside the function field `K(X)`, is the union of these sections over
the open neighbourhoods `V` of `η`. This set is
`{0} ∪ {φ ∈ K(X)^× : coeff_P (div φ + M) ≥ 0 for every horizontal prime divisor P}`.

A horizontal prime divisor meets `π⁻¹ V` for every open `V ∋ η`, since its image is dense; this
gives one inclusion. Conversely, the finitely many prime divisors at which `div φ + M` is
negative are vertical, so the closures of their images are proper closed subsets of `U`, none
containing `η`, and on the complement `V` of their union `φ` is a section of `𝒪_X(M)` over
`π⁻¹ V`.

## Main results

* `pushforward_stalk_genericPoint_eq`: the rational functions that are sections of `𝒪_X(M)`
  over `π⁻¹ V` for some open neighbourhood `V` of the generic point of `U` are `0` and the
  units `φ` with `div φ + M` nonnegative along every horizontal prime divisor.

## Implementation notes

The stalk is described as a subset of `K(X)`: a rational function `φ` lies in it when its
restriction to `π⁻¹ V` belongs to `𝒪_X(M)(π⁻¹ V)`, which is by definition the module of sections
of `π_* 𝒪_X(M)` over `V`, for some open `V ∋ η`. When `π` is dominant every such `π⁻¹ V` is
nonempty, the restriction `K(X) → 𝒦_X(π⁻¹ V)` is then an isomorphism, and this union is the
image of the stalk `(π_* 𝒪_X(M))_η` in `K(X)`. The equality of sets holds without dominance:
if `π` is not dominant, both sides are all of `K(X)`.

In [BCHM], `π` is projective and dominant, `X` is a normal complex variety and `U` is a variety.
Only the following are used: `X` is integral, locally Noetherian, quasi-compact and normal (so
that divisorial sheaves and principal divisors are defined and `K(X)` is a field), and `U` is
irreducible (so that it has a generic point). Closedness of `π` is not needed, since one may
remove the closures of the images of the vertical prime divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

variable {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IrreducibleSpace U]

/-- For a unit `u` of `K(X)`, the component of `u` along `E` is a section of `𝒪_X(M)` at `E` if
and only if `div u + M` is nonnegative along `E`. -/
private theorem ordGE_iff (M : Divisor X) (E : PrimeDivisor X) (u : (RationalFunctions X)ˣ) :
    E.OrdGE (-M.coeff E) ((u : RationalFunctions X) E.component) ↔
      0 ≤ (principalDivisor u + M).coeff E := by
  haveI := (RationalFunctions.isField_stalk X E.component).nontrivial
  have hne : (u : RationalFunctions X) E.component ≠ 0 :=
    (u.isUnit.map (Pi.evalRingHom _ E.component)).ne_zero
  unfold PrimeDivisor.OrdGE
  rw [E.valuation_component u, WithZero.exp_le_exp]
  simp only [hne, false_or, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
  omega

/-- On an integral scheme, a nonzero rational function is a unit. -/
private theorem isUnit_of_ne_zero (φ : RationalFunctions X) (h : φ ≠ 0) : IsUnit φ := by
  have hsub : Subsingleton (irreducibleComponents X) := by
    have h1 := irreducibleComponents_eq_singleton (X := X)
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 ∈ ({Set.univ} : Set (Set X)) := by rw [← h1]; exact a.2
    have hb : b.1 ∈ ({Set.univ} : Set (Set X)) := by rw [← h1]; exact b.2
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  obtain ⟨Z, hZ⟩ := Function.ne_iff.mp h
  refine Pi.isUnit_iff.mpr fun Z' => ?_
  obtain rfl : Z' = Z := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk X Z').mul_inv_cancel hZ
  exact ⟨⟨_, b, hb, by rwa [mul_comm]⟩, rfl⟩

/-- The stalk at the generic point `η` of `U` of the push-forward `π_* 𝒪_X(M)`, as a subset of
`K(X)`: the rational functions that are sections of `𝒪_X(M)` over `π⁻¹ V` for some open
neighbourhood `V` of `η` are `0` together with the units `φ` such that `div φ + M` has
nonnegative coefficient at every prime divisor horizontal over `U`. -/
@[mmp "lem_bpr_generic_fibre_stalk_sections"]
public theorem pushforward_stalk_genericPoint_eq (π : X ⟶ U) (M : Divisor X) :
    {φ : RationalFunctions X | ∃ V : U.Opens, genericPoint U ∈ V ∧
        rationalFunctionsRestrict (π ⁻¹ᵁ V) φ ∈ M.divisorialSubmodule (π ⁻¹ᵁ V)} =
      {0} ∪ Units.val '' {φ : (RationalFunctions X)ˣ | ∀ P : PrimeDivisor X,
        P.IsHorizontal π → 0 ≤ (principalDivisor φ + M).coeff P} := by
  ext φ
  constructor
  · rintro ⟨V, hηV, hV⟩
    by_cases h0 : φ = 0
    · exact Or.inl h0
    · refine Or.inr ⟨(isUnit_of_ne_zero φ h0).unit, ?_, rfl⟩
      intro P hP
      obtain ⟨y, hyV, hy⟩ := hP.inter_open_nonempty (V : Set U) V.isOpen ⟨_, hηV⟩
      obtain ⟨x, hx, rfl⟩ := hy
      exact (ordGE_iff M P _).mp (hV P ⟨x, hx, hyV⟩)
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨⊤, trivial, fun E _ => PrimeDivisor.OrdGE.zero _⟩
    · set B : Set (PrimeDivisor X) := {E | ¬ 0 ≤ (principalDivisor u + M).coeff E}
      have hBfin : B.Finite := (principalDivisor u + M).support.finite_toSet.subset
        fun E hE => Finsupp.mem_support_iff.mpr fun h => hE (h ▸ le_rfl)
      let V : U.Opens := ⟨⋂ E ∈ B, (closure (π '' (E.support : Set X)))ᶜ,
        hBfin.isOpen_biInter fun E _ => isClosed_closure.isOpen_compl⟩
      refine ⟨V, Set.mem_iInter₂.mpr fun E hE hmem => hE (hu E ?_), fun E hE => ?_⟩
      · intro x
        have hx : x ∈ closure {genericPoint U} := by
          rw [(genericPoint_spec U).def]; trivial
        exact closure_minimal (Set.singleton_subset_iff.2 hmem) isClosed_closure hx
      · obtain ⟨x, hxE, hxV⟩ := hE
        refine (ordGE_iff M E u).mpr ?_
        by_contra hne
        have hxV' : π x ∈ ⋂ E ∈ B, (closure (π '' (E.support : Set X)))ᶜ := hxV
        exact (Set.mem_iInter₂.mp hxV' E hne) (subset_closure ⟨x, hxE, rfl⟩)

end MMP.Mori.Divisor

end
