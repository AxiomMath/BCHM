module
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.AlgebraicGeometry.Positivity.RelativeBigDecomposition
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
# The zero divisor is relatively big for a birational morphism

Let `f : Y ⟶ Z` be a birational morphism of projective varieties over a field `k`, with `Y` normal.
Following Definition 3.22 of [KollarMori], a divisor `D` on `Y` is `f`-big
(`Mori.Divisor.IsRelativelyBig`) if, with `n = dim Y - dim f(Y)`, there is `c > 0` such that the
rank of `f_* 𝒪_Y(mD)` at the generic point of `f(Y)` exceeds `c mⁿ` for all large `m`; a
`ℚ`-divisor `D` is `f`-big (`Mori.QDivisor.IsRelativelyBig`) if some positive multiple of `D` is an
`f`-big Cartier divisor. The zero `ℚ`-divisor on `Y` is `f`-big: since `f` is birational, its
generic fibre is zero-dimensional, so `n = 0`, and for every `m` the sheaf
`f_* 𝒪_Y(m · 0) = f_* 𝒪_Y` has rank `1` at the generic point of `f(Y)`, which exceeds `(1/2) m⁰`.

## Main results

* `Mori.QDivisor.isRelativelyBig_zero_of_isBirationalMorphism`: the zero `ℚ`-divisor is `f`-big for
  a birational morphism `f` of projective varieties.

## Implementation notes

The base is an arbitrary field `k`. `Mori.QDivisor.IsRelativelyBig` is defined only on integral,
locally noetherian, normal schemes, so `Y` is assumed integral, locally noetherian and normal.
Birationality of `f` is `Mori.IsBirationalMorphism f`, and `f` is a morphism over `k`:
`f ≫ sZ = sY` for the structure morphisms `sY : Y ⟶ Spec k` and `sZ : Z ⟶ Spec k`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

open AlgebraicGeometry CategoryTheory

namespace MMP.Mori

/-- On an integral proper scheme of dimension zero an invertible sheaf has a nonzero section. -/
private theorem finrank_ne_zero_of_dim_zero_aux {κ : Type} [Field κ] {Z : Scheme.{0}}
    (g : Z ⟶ Spec (.of κ)) [IsProper g] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hd : topologicalKrullDim Z = 0) (P : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 P] :
    Module.finrank κ (cohomologyOverField κ g P 0) ≠ 0 := by
  have hall : ∀ x : Z, x = genericPoint Z := by
    intro x
    have hmin := Order.krullDim_nonpos_iff_forall_isMin.1 (le_of_eq hd)
    let W : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let T : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
    have hTW : T ≤ W := hmin T fun _ _ => Set.mem_univ _
    have hx : IsGenericPoint x ⊤ := by
      change closure {x} = Set.univ
      exact Set.eq_univ_of_univ_subset hTW
    exact hx.eq (genericPoint_spec Z)
  obtain ⟨U, -, e, hxU, he⟩ := MMP.Intersection.exists_isTrivializingGenerator P
    (show genericPoint Z ∈ (⊤ : Z.Opens) from trivial)
  have hU : U = ⊤ := eq_top_iff.2 fun y _ => by rw [hall y]; exact hxU
  subst hU
  have he0 : e ≠ 0 := by
    intro h0
    have h1 := (he ⊤ le_rfl).1 (a₁ := (1 : Γ(Z, ⊤))) (a₂ := 0) (by
      simp only [MMP.Intersection.modules_map_id, h0, smul_zero])
    exact one_ne_zero h1
  haveI : SheafOfModules.IsCoherent P :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z P
  haveI := finiteDimensional_cohomologyOverField_of_isProper κ g P 0
  haveI : Nontrivial (cohomologyOverField κ g P 0) :=
    @Equiv.nontrivial _ _ (cohomologyOverFieldZeroIsoSections κ g P).toLinearEquiv.toEquiv
      ⟨⟨e, 0, he0⟩⟩
  exact (Module.finrank_pos (R := κ) (M := cohomologyOverField κ g P 0)).ne'

/-- For a birational morphism of integral schemes, the residue field at the generic point of the
source has transcendence degree zero over the residue field at its image. -/
private theorem residueFieldTranscendenceDegree_genericPoint_eq_zero_aux {Y Z : Scheme.{0}}
    [IsIntegral Y] [IsIntegral Z] (h : Y ⟶ Z) (hb : IsBirationalMorphism h) :
    residueFieldTranscendenceDegree h (genericPoint Y) = 0 := by
  haveI : IsDominant h := hb.isDominant
  have hbij := hb.functionFieldMap_bijective
  have hn := AlgebraicGeometry.residueFieldMap_comp_genericResidueEquivOfDominant h
  have hsurj : Function.Surjective (h.residueFieldMap (genericPoint Y)).hom := by
    intro x
    obtain ⟨y, hy⟩ := hbij.surjective ((AlgebraicGeometry.genericResidueEquiv Y).symm x)
    refine ⟨AlgebraicGeometry.genericResidueEquivOfDominant h y, ?_⟩
    have := congrArg (fun φ => φ y) hn
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, hy]
    simp
  letI := (h.residueFieldMap (genericPoint Y)).hom.toAlgebra
  have : Algebra.IsAlgebraic (Z.residueField (h (genericPoint Y)))
      (Y.residueField (genericPoint Y)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj x
    exact isAlgebraic_algebraMap a
  unfold residueFieldTranscendenceDegree
  rw [_root_.trdeg_eq_zero]
  simp

/-- **The zero divisor is relatively big for a birational morphism.** For a birational morphism
`f : Y ⟶ Z` of projective varieties over a field `k`, with `Y` normal, the zero `ℚ`-divisor on `Y`
is `f`-big. -/
@[mmp "lem_bqp_zero_big_over_birational"]
public theorem QDivisor.isRelativelyBig_zero_of_isBirationalMorphism {k : Type} [Field k]
    {Y Z : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k)) (hY : IsProjectiveVariety k sY)
    (hZ : IsProjectiveVariety k sZ) (f : Y ⟶ Z) (hf : f ≫ sZ = sY)
    (hbir : IsBirationalMorphism f) : (0 : QDivisor Y).IsRelativelyBig f := by
  haveI := hY
  haveI := hZ
  haveI : IsIntegral Z := inferInstance
  haveI : IsProper (f ≫ sZ) := hf ▸ (inferInstance : IsProper sY)
  haveI : IsProper f := IsProper.of_comp f sZ
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hfib : topologicalKrullDim (f.fiber (f (genericPoint Y))) = 0 := by
    rw [MMP.Flips.topologicalKrullDim_fiber_genericPoint,
      residueFieldTranscendenceDegree_genericPoint_eq_zero_aux f hbir]
    rfl
  obtain ⟨a, ha⟩ : ∃ a : ℕ, topologicalKrullDim Y = a := by
    have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sY
    have hbot : topologicalKrullDim Y ≠ ⊥ := fun hb =>
      ((Order.krullDim_eq_bot_iff.mp hb).false
        (TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint Y))).elim
    induction hX : topologicalKrullDim Y using WithBot.recBotCoe with
    | bot => exact absurd hX hbot
    | coe a' =>
      have ha : a' ≠ ⊤ := by
        rintro rfl
        exact h1 hX
      lift a' to ℕ using ha
      exact ⟨a', rfl⟩
  have hb' : topologicalKrullDim (closure (Set.range f.base)) = a := by
    have := MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range f k sY sZ hf
    rw [hfib, zero_add, ha] at this
    exact this.symm
  have hrank : relativeGenericRank f (0 : Divisor Y).divisorialSheaf ≠ 0 := by
    haveI := (Divisor.isCartier_zero (X := Y)).isInvertibleModule_divisorialSheaf
    haveI : IsProper (f.fiberToSpecResidueField (f (genericPoint Y))) :=
      inferInstanceAs (IsProper (Limits.pullback.snd f (Z.fromSpecResidueField _)))
    haveI : IsIntegral (f.fiber (f (genericPoint Y))) := MMP.Mori.isIntegral_generic_fibre f
    haveI := isLocallyNoetherian_fiber_of_locallyOfFiniteType f (f (genericPoint Y))
    rw [MMP.Mori.relativeGenericRank_eq_finrank_fibre f]
    exact finrank_ne_zero_of_dim_zero_aux _ hfib _
  refine ⟨1, one_pos, 0, by simp, Divisor.isCartier_zero, a, a, ha, hb', 1 / 2, by norm_num, 0,
    fun m _ => ?_⟩
  rw [smul_zero, Nat.sub_self, pow_zero, mul_one]
  have : (1 : ℝ) ≤ relativeGenericRank f (0 : Divisor Y).divisorialSheaf := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hrank
  linarith

end MMP.Mori
