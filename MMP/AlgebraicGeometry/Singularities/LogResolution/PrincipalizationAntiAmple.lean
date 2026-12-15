module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Singularities.LogResolution.Basic
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.Conductor.AntiampleSncDomination
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization
public import MMP.AlgebraicGeometry.Morphisms.Birational.BiregularLocusCodimOnePoints
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# A principalized model with an anti-ample divisor over the non-biregular locus

Let `S` be a normal quasi-projective complex variety and `f₀ : W₀ ⟶ S` a projective birational
morphism from a smooth variety `W₀`. There are a smooth quasi-projective variety `W`, a
projective birational morphism `r : W ⟶ W₀` and a Cartier divisor `D` on `W` such that `-D` is
`(r ≫ f₀)`-ample and every prime divisor `P` of `W` occurring in `D` maps into the complement of
the biregular locus of `f₀`, the union of the opens of `S` over which `f₀` is an isomorphism.

## Main results

* `Intersection.IsResolution.exists_isRelativelyAmpleCartier_neg`: for a projective birational
  morphism `f₀ : W₀ ⟶ S` from a smooth variety onto a normal quasi-projective complex variety,
  there are a smooth quasi-projective `W`, a projective birational `r : W ⟶ W₀` and a divisor `D`
  on `W` with `-D` Cartier and `(r ≫ f₀)`-ample, whose prime components all map into the complement
  of `Mori.biregularLocus f₀`.

## Implementation notes

"`f₀` is a projective birational morphism from a smooth variety" is
`Intersection.IsResolution sS f₀`, which also records that `S` is a variety; likewise "`W` is
smooth and `r` is projective birational" is `Intersection.IsResolution (f₀ ≫ sS) r`.
Quasi-projectivity of `W` is that of its structure morphism `r ≫ f₀ ≫ sS`. Relative ampleness of
the Cartier divisor `-D` is `Flips.IsRelativelyAmpleCartier`, which includes that `-D`
(equivalently `D`) is Cartier; it is stated under local Noetherianity, normality and
quasi-compactness of `W`, which hold for a smooth variety and are provided with `W`. The biregular
locus of `f₀` is `Mori.biregularLocus f₀`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MMP.Mori

namespace MMP.Intersection.IsResolution

/-- Let `S` be a normal quasi-projective complex variety and `f₀ : W₀ ⟶ S` a projective birational
morphism from a smooth variety. There are a smooth quasi-projective variety `W`, a projective
birational morphism `r : W ⟶ W₀` and a divisor `D` on `W` with `-D` Cartier and `(r ≫ f₀)`-ample,
such that the image under `r ≫ f₀` of every prime divisor `P` of `W` with nonzero coefficient in
`D` is disjoint from `Mori.biregularLocus f₀`. -/
@[mmp "lem_bpr_principalization_antiample"]
public theorem exists_isRelativelyAmpleCartier_neg {S W₀ : Scheme.{0}} [IsNormal S]
    {sS : S ⟶ Spec (.of ℂ)} (hS : MMP.Mori.IsQuasiProjectiveVariety ℂ sS) {f₀ : W₀ ⟶ S}
    (hf₀ : MMP.Intersection.IsResolution sS f₀) :
    ∃ (W : Scheme.{0}) (r : W ⟶ W₀) (_ : IsLocallyNoetherian W) (_ : IsNormal W)
      (_ : CompactSpace W),
      MMP.Intersection.IsResolution (f₀ ≫ sS) r ∧
      MMP.Mori.IsQuasiProjectiveVariety ℂ (r ≫ f₀ ≫ sS) ∧
      ∃ D : Divisor W, MMP.Flips.IsRelativelyAmpleCartier (r ≫ f₀) (-D) ∧
        ∀ P : MMP.Mori.PrimeDivisor W, D.coeff P ≠ 0 →
          f₀.base '' (r.base '' (P.support : Set W)) ⊆ ((biregularLocus f₀ : Set S))ᶜ := by
  classical
  haveI : IsIntegral S := hf₀.1.toIsIntegral
  haveI : IsIntegral W₀ := hf₀.2.1.toIsIntegral
  have hgenbir : genericPoint S ∈ biregularLocus f₀ := by
    haveI : IsProper f₀ := isProper_of_isProjectiveMorphism _ hf₀.2.2.2.1
    refine MMP.Mori.mem_biregularLocus_of_ringKrullDim_stalk_le_one ⟨hf₀.1, inferInstance⟩ f₀
      hf₀.2.1 hf₀.2.2.2.2 ?_
    rw [ringKrullDim_stalk_eq_coheight]
    rw [Order.coheight_eq_zero.2 fun z _ =>
      Scheme.le_iff_specializes.2 (genericPoint_specializes z)]
    exact_mod_cast zero_le_one
  have hEempty : (MMP.Resolution.OrderedDivisor.empty W₀).IsOrderedSNC (f₀ ≫ sS) := by
    haveI : LocallyOfFiniteType sS := hf₀.1.toLocallyOfFiniteType
    haveI : LocallyOfFiniteType (f₀ ≫ sS) := hf₀.2.1.toLocallyOfFiniteType
    haveI : Smooth (f₀ ≫ sS) := MMP.Resolution.Aux.smooth_of_isSmoothScheme' _ hf₀.2.2.1
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun x => ?_⟩
    have := isRegularLocalRing_stalk_of_smooth_over_field (f₀ ≫ sS) x
    obtain ⟨n, z, hz⟩ := MMP.Mori.exists_isRegularSystemOfParameters (W₀.presheaf.stalk x)
    exact ⟨n, z, fun i => i.1.elim0, hz, fun i => i.1.elim0, fun i => i.1.elim0⟩
  have hKtop : genericPoint S ∉ (⊤ : S.IdealSheafData).support := by
    rw [Scheme.IdealSheafData.support_top]; exact id
  have htop : MMP.Resolution.IsNonzeroAtGenericPoints (⊤ : W₀.IdealSheafData) :=
    MMP.Resolution.isNonzeroAtGenericPoints_of_genericPoint_notMem _
      (by rw [Scheme.IdealSheafData.support_top]; exact id)
  obtain ⟨I, -, -, hIbir, B, -, -, -, -, _, _, _, hres, hWqp, hrH, hriso, -, DJ,
    -, hDJmem, -, D, -, hD0, hDc, hDamp⟩ :=
    MMP.Fourfold.exists_principalization_isRelativelyAmple_neg hS hf₀ hgenbir ⊤ hKtop ⊤ htop
      (MMP.Resolution.OrderedDivisor.empty W₀) hEempty
  have hnodouble : ∀ y : W₀, y ∉ (MMP.Resolution.OrderedDivisor.empty W₀).doubleLocus :=
    fun _ ⟨i, _⟩ => i.elim0
  rw [← Scheme.IdealSheafData.one_eq_top, mul_one] at hriso hDJmem
  have hIW : ∀ y : W₀, y ∈ (I.comap f₀).support → f₀ y ∈ I.support := fun y hy => by
    rwa [Scheme.IdealSheafData.support_comap] at hy
  haveI : IsIntegral B.target := hres.2.1.toIsIntegral
  have hgenI : genericPoint W₀ ∉ (I.comap f₀).support := by
    intro h
    have h' := hIW _ h
    have hg : f₀ (genericPoint W₀) = genericPoint S := by
      haveI : IsDominant f₀ := hf₀.2.2.2.2.isDominant
      exact map_genericPoint_of_isDominant f₀
    rw [hg] at h'
    exact hIbir _ hgenbir hKtop h'
  have hbir : MMP.Mori.IsBirationalMorphism B.toBase := by
    set U : W₀.Opens := ⟨((I.comap f₀).support : Set W₀)ᶜ,
      (I.comap f₀).support.isClosed.isOpen_compl⟩ with hU
    haveI : IsIso (B.toBase ∣_ U) := hriso U (Set.disjoint_union_right.2
      ⟨disjoint_compl_left, Set.disjoint_left.2 fun y _ => hnodouble y⟩)
    exact MMP.Resolution.isBirationalMorphism_of_isIso_restrict _ U ⟨genericPoint W₀, hgenI⟩
  refine ⟨B.target, B.toBase, inferInstance, inferInstance, inferInstance, ?_, ?_, D, ?_, ?_⟩
  · refine ⟨hf₀.2.1, ?_, ?_, hrH, hbir⟩
    · simpa only [Category.assoc] using hres.2.1
    · simpa only [Category.assoc] using hres.2.2.1
  · simpa only [Category.assoc] using hWqp
  · haveI : IsProper (B.toBase ≫ f₀) := isProper_of_isProjectiveMorphism _ hres.2.2.2.1
    exact MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hDc hDamp
  · intro P hP
    have hPJ : P ∈ DJ.support := by
      by_contra h
      exact hnodouble _ (hD0 P h hP)
    have hη : f₀ (B.toBase P.genericPoint) ∈ I.support := hIW _ ((hDJmem P).1 hPJ)
    have hnb : f₀ (B.toBase P.genericPoint) ∉ biregularLocus f₀ := fun hb =>
      hIbir _ hb hKtop hη
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hwb
    refine hnb ?_
    have hspP : P.genericPoint ⤳ w := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hw
      exact specializes_iff_mem_closure.2 hw
    have hsp := (hspP.map B.toBase.base.hom.continuous).map f₀.base.hom.continuous
    exact hsp.mem_open (biregularLocus f₀).isOpen hwb

end MMP.Intersection.IsResolution

end
