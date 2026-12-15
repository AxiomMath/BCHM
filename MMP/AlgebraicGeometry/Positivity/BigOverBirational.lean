module
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.RelativeBigDecomposition
import MMP.AlgebraicGeometry.Dimension.IntegralLocallyOfFiniteType
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.FiberRankIsomorphismInvariant
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

/-!
# Every divisor is big over a birational base

This file proves that for a projective birational morphism `g : Y ⟶ X` of integral schemes over a
field `k`, with `Y` normal, every `ℝ`-divisor `D` on `Y` is big over `X` along `g` in the sense of
`RDivisor.IsBigOver`: `lim sup_m h⁰_η(𝒪_Y(⌊mD⌋)) / m^d > 0`, where `η` is the generic point of
`X`, `h⁰_η(F)` is the rank over the residue field `κ(η)` of the stalk of `g_* F` at `η`, and
`d = dim Y - dim X`. Since `g` is birational, `dim Y = dim X` and `d = 0`. For every `m` the stalk
of `g_* 𝒪_Y(⌊mD⌋)` at `η` is the stalk of `𝒪_Y(⌊mD⌋)` at the generic point of `Y`, which is the
function field of `Y`, isomorphic to `κ(η)` through `g`; so `h⁰_η(𝒪_Y(⌊mD⌋)) = 1` and the
`lim sup` is `1 > 0`.

## Main results

* `RDivisor.isBigOver_of_isBirationalMorphism`: every `ℝ`-divisor on `Y` is big over `X` along
  a projective birational morphism `g : Y ⟶ X`.

## Implementation notes

The varieties live over an arbitrary field `k`. Only `X` carries a structure morphism
`sX : X ⟶ Spec k`, locally of finite type; `Y` is then locally of finite type over `k` through
the projective morphism `g`. Both schemes are integral, so their dimensions are the
transcendence degrees of their function fields, which agree since `g` is birational. Normality
of `X` is not used and is not assumed. `Y` is locally Noetherian and normal, the setting in
which `ℝ`-divisors and divisorial sheaves on `Y` are defined.

The divisorial sheaf `𝒪_Y(M)` is trivial over the preimage of the complement of the image of the
support of `M`, an open neighbourhood of the generic point of `X`; the generic rank is local on
the base, so it equals that of `g_* 𝒪_Y`, which is computed through the product decomposition of
the stalk of a proper direct image along the fibre over the generic point.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Helpers

/-- The generic rank only depends on the isomorphism class of the module. -/
private theorem relativeGenericRank_congr' {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Y)
    {F G : X.Modules} (e : F ≅ G) : relativeGenericRank f F = relativeGenericRank f G :=
  Scheme.Modules.fiberRank_eq_of_iso ((Scheme.Modules.pushforward f).mapIso e) _

/-- **The generic rank of `g_* 𝒪_Y`.** For a proper birational morphism `g : Y ⟶ X` of integral
schemes, with `Y` locally Noetherian and whose generic fibre is the generic point of `Y`, the
direct image `g_* 𝒪_Y` has rank one at the generic point of `X`. -/
private theorem relativeGenericRank_structureSheafModule {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] (g : Y ⟶ X) [IsProper g]
    (hgb : IsBirationalMorphism g) (hfib : ∀ z : Y, g z = genericPoint X → z = genericPoint Y) :
    relativeGenericRank g (structureSheafModule Y) = 1 := by
  classical
  have := hgb.isDominant
  have hgen : g (genericPoint Y) = genericPoint X := map_genericPoint_of_isDominant g
  have hfib' : ∀ z : Y, g z = g (genericPoint Y) → z = genericPoint Y := fun z hz =>
    hfib z (hz.trans hgen)
  set F : Y.Modules := structureSheafModule Y
  haveI : SheafOfModules.IsCoherent F := inferInstance
  haveI : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have h1 : Scheme.Modules.fiberRank F (genericPoint Y) = 1 :=
    Scheme.Modules.fiberRank_unit_eq_one _
  rw [fiberRank_eq_finrank_stalk_of_isField _ _ (isField_stalk_genericPoint Y)] at h1
  have hηmem : genericPoint Y ∈ SheafOfModules.supp F := by
    refine (SheafOfModules.mem_supp_iff_nontrivial_stalk F _).mpr ?_
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    letI := F.val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier (genericPoint Y)
    haveI : Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (genericPoint Y)) :=
      hnt
    have h0 : Module.finrank (Y.presheaf.stalk (genericPoint Y))
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (genericPoint Y)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hsupp : SheafOfModules.supp F = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (genericPoint_spec Y).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hηmem) (SheafOfModules.isClosed_supp F)
  letI : Unique ↥{z : Y | g z = g (genericPoint Y) ∧ z ∈ SheafOfModules.supp F} :=
    { default := ⟨genericPoint Y, rfl, hηmem⟩
      uniq := fun z => Subtype.ext (hfib' z.1 z.2.1) }
  have hcomp : (Set.univ : Set ↥(SheafOfModules.supp F)) ∈
      irreducibleComponents ↥(SheafOfModules.supp F) := by
    haveI : IrreducibleSpace ↥(SheafOfModules.supp F) :=
      ((Homeomorph.setCongr hsupp).trans (Homeomorph.Set.univ Y)).symm.surjective.irreducibleSpace
        ((Homeomorph.setCongr hsupp).trans (Homeomorph.Set.univ Y)).symm.continuous
    rw [irreducibleComponents_eq_singleton]
    rfl
  have hgenS : ∀ z : ↥{z : Y | g z = g (genericPoint Y) ∧ z ∈ SheafOfModules.supp F},
      ∃ W : irreducibleComponents (SheafOfModules.supp F : Set Y),
      IsGenericPoint z.1 (Subtype.val '' W.1 : Set Y) := by
    intro z
    refine ⟨⟨Set.univ, hcomp⟩, ?_⟩
    rw [hfib' z.1 z.2.1, Subtype.coe_image_univ, hsupp]
    exact Set.top_eq_univ (α := Y) ▸ genericPoint_spec Y
  have hfield : IsField (X.presheaf.stalk (g (genericPoint Y))) := by
    rw [hgen]
    exact isField_stalk_genericPoint X
  unfold relativeGenericRank
  rw [fiberRank_eq_finrank_stalk_of_isField _ _ hfield]
  letI := Stacks.Chow.supportFibreStalkModule g F (g (genericPoint Y))
  let e := Stacks.Chow.pushforwardStalkLinearEquivPi g F (SheafOfModules.isClosed_supp F)
    (g (genericPoint Y)) (Stacks.Chow.locallyFinite_irreducibleComponents_supp F) hgenS
  refine (LinearEquiv.finrank_eq
    (e.trans (LinearEquiv.piUnique (X.presheaf.stalk (g (genericPoint Y))) _))).trans (h1 ▸ ?_)
  have hbij : Function.Bijective (g.stalkMap (genericPoint Y)).hom := by
    refine ⟨?_, ?_⟩
    · letI := hfield.toField
      exact RingHom.injective _
    · intro b
      obtain ⟨a, ha⟩ := hgb.functionFieldMap_bijective.2 b
      exact ⟨_, ha⟩
  letI := F.val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier (genericPoint Y)
  unfold Module.finrank
  congr 1
  exact rank_eq_of_equiv_equiv (g.stalkMap (genericPoint Y)).hom (AddEquiv.refl _) hbij
    fun _ _ => rfl

/-- **The generic rank of a divisorial sheaf over a birational base.** For a proper birational
morphism `g : Y ⟶ X` of integral schemes, with `Y` locally Noetherian and normal and whose
generic fibre is the generic point of `Y`, the direct image of the divisorial sheaf of every
divisor has rank one at the generic point of `X`. -/
private theorem relativeGenericRank_divisorialSheaf_eq_one {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (g : Y ⟶ X) [IsProper g]
    (hgb : IsBirationalMorphism g) (hfib : ∀ z : Y, g z = genericPoint X → z = genericPoint Y)
    (M : Divisor Y) : relativeGenericRank g M.divisorialSheaf = 1 := by
  have := hgb.isDominant
  have hgen : g (genericPoint Y) = genericPoint X := map_genericPoint_of_isDominant g
  let V : X.Opens := ⟨(g '' (M.supp : Set Y))ᶜ, (g.isClosedMap _ M.supp.isClosed).isOpen_compl⟩
  have hηV : genericPoint X ∈ V := by
    rintro ⟨z, hz, hzη⟩
    obtain rfl := hfib z hzη
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hz
    exact Threefold.Mori.OpenRestriction.genericPoint_notMem_support E hE
  have hU : ∀ E : PrimeDivisor Y, (E.support ∩ (g ⁻¹ᵁ V : Y.Opens)).Nonempty →
      M.coeff E = (0 : Divisor Y).coeff E := by
    rintro E ⟨x, hxE, hxU⟩
    by_contra hne
    exact hxU ⟨x, DivisorWithCoeffs.support_subset_supp hne hxE, rfl⟩
  haveI : Nonempty (g ⁻¹ᵁ V) := ⟨⟨genericPoint Y, by
    change g (genericPoint Y) ∈ V
    rw [hgen]
    exact hηV⟩⟩
  haveI : IsIntegral (g ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ V).ι
  rw [← relativeGenericRank_morphismRestrict g V M.divisorialSheaf]
  rw [relativeGenericRank_congr' (g ∣_ V) (Divisor.restrictDivisorialSheafIsoOfEqOn hU),
    relativeGenericRank_morphismRestrict g V,
    relativeGenericRank_congr' g Divisor.divisorialSheafZeroIso]
  exact relativeGenericRank_structureSheafModule g hgb hfib

/-- A birational morphism of integral schemes locally of finite type over a field preserves the
dimension. -/
private theorem topologicalKrullDim_eq_of_isBirationalMorphism_of_locallyOfFiniteType
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] {g : Y ⟶ X}
    [LocallyOfFiniteType (g ≫ sX)] (hgb : IsBirationalMorphism g) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  obtain ⟨W, hWne, hW⟩ := hgb.exists_isOpenImmersion
  have : Nonempty W := hWne.to_subtype
  rw [AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen k X sX _
      (W.ι ≫ g).isOpenEmbedding.isOpen_range (Set.range_nonempty _),
    AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen k Y (g ≫ sX) _ W.isOpen hWne]
  exact ((W.ι ≫ g).isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph
    |>.topologicalKrullDim_eq.symm

end Helpers

end MMP.Mori

namespace MMP.Mori.RDivisor

/-- **Every divisor is big over a birational base.** Let `g : Y ⟶ X` be a projective birational
morphism from a normal integral scheme `Y` to an integral scheme `X` locally of finite type over
a field `k`. Then every `ℝ`-divisor `D` on `Y` is big over `X` along `g`. -/
@[mmp "lem_bqp_big_over_birational"]
public theorem isBigOver_of_isBirationalMorphism {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] [IsIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {g : Y ⟶ X} (hg : IsGrothendieckProjective g) (hgb : IsBirationalMorphism g)
    (D : RDivisor Y) : D.IsBigOver g := by
  haveI : IsProper g := hg.isProper
  haveI : LocallyOfFiniteType (g ≫ sX) := inferInstance
  have hdom : IsDominant g := hgb.isDominant
  obtain ⟨a, ha⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sX
  have hYa : topologicalKrullDim Y = a :=
    (topologicalKrullDim_eq_of_isBirationalMorphism_of_locallyOfFiniteType sX hgb).symm.trans ha
  have hfib : ∀ z : Y, g z = genericPoint X → z = genericPoint Y := fun z hz =>
    eq_genericPoint_of_map_eq_genericPoint_of_dim_eq g g.isClosedMap hYa ha hz
  refine ⟨hg, hdom, a, a, hYa, ha, ?_⟩
  have hrank : ∀ m : ℕ,
      relativeGenericRank g (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf = 1 :=
    fun m => relativeGenericRank_divisorialSheaf_eq_one g hgb hfib _
  simp only [hrank, Nat.sub_self, pow_zero, Nat.cast_one]
  rw [Filter.limsup_const]
  norm_num

end MMP.Mori.RDivisor
