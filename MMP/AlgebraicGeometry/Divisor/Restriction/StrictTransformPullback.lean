module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre
import MMP.AlgebraicGeometry.Divisor.PrimeDivisorGenericPoint

/-!
# Restriction commutes with pull-back to a strict transform

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a field `k`, `P` a prime
divisor of `X` and `P_Y` its strict transform $f^{-1}_* P$. Let `jS : S ⟶ X` and `jT : T ⟶ Y` be
closed immersions of integral normal schemes with images `P` and `P_Y`, and `g : T ⟶ S` the
restriction of `f`, so that `jT ≫ f = g ≫ jS`. If `D` is an `ℝ`-Cartier divisor on `X` with
`D.coeff P = 0` and `G` is its pull-back $f^*D$, then `G.coeff P_Y = 0` and the restriction of `G`
to `T` is the pull-back along `g` of the restriction of `D` to `S`: $(f^*D)|_T = g^*(D|_S)$.

Writing $D = \sum_i r_i L_i$ with $L_i$ Cartier of coefficient $0$ at `P`, one has
$f^*D = \sum_i r_i f^*L_i$, where the coefficient of $f^*L_i$ at `P_Y` is that of $L_i$ at `P`,
which is $0$; moreover the pull-backs of $L_i$ along `jT ≫ f` and `g ≫ jS` agree, since a local
equation of $L_i$ pulls back to the same function along both composites.

## Main results

* `Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction`: if `G` is the pull-back of `D`
  along `f`, `Θ` the restriction of `D` to `S` and `Θ_T` the restriction of `G` to `T`, then `Θ_T`
  is the pull-back of `Θ` along `g`.

## Implementation notes

The restrictions $D|_S$ and $(f^*D)|_T$ (`Mori.RDivisor.IsRestriction`) and the pull-backs $f^*D$
and $g^*(D|_S)$ (`Flips.IsRCartierPullback`) are relations, each determining its last argument
uniquely (`Mori.RDivisor.existsUnique_isRestriction`, `Flips.IsRCartierPullback.eq`). The equality
$(f^*D)|_T = g^*(D|_S)$ is therefore stated as: if `IsRCartierPullback f D G`,
`D.IsRestriction jS P Θ` and `G.IsRestriction jT P_Y Θ_T`, then `IsRCartierPullback g Θ Θ_T`; in
particular `Θ` is `ℝ`-Cartier. The hypotheses that `D` is `ℝ`-Cartier with `D.coeff P = 0` are part
of the hypothesis `D.IsRestriction jS P Θ`. The strict transform `P_Y` is the image of `P` under
`Mori.RationalMap.transformPrimeDivisor` applied to the inverse rational map
`Mori.RationalMap.IsBirational.inverse hf` of `f`. In [BCHM] the base field is `ℂ`; here `k` is an
arbitrary field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Flips

/-- **Restriction commutes with pull-back to a strict transform.** Let `f : Y ⟶ X` be a proper
birational morphism of normal varieties over `k`, `P` a prime divisor of `X` with strict transform
`P_Y`, `jS : S ⟶ X` and `jT : T ⟶ Y` closed immersions of integral normal schemes with images `P`
and `P_Y`, and `g : T ⟶ S` with `jT ≫ f = g ≫ jS`. If `G` is the pull-back of an `ℝ`-divisor `D` on
`X` along `f`, `Θ` the restriction of `D` to `S` and `Θ_T` the restriction of `G` to `T`, then
`Θ_T` is the pull-back of `Θ` along `g`; that is, $(f^*D)|_T = g^*(D|_S)$. -/
@[mmp "lem_bpr_restriction_pullback"]
public theorem IsRCartierPullback.isRCartierPullback_of_isRestriction {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormal S] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) {P : Mori.PrimeDivisor X} {P_Y : Mori.PrimeDivisor Y}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some P_Y)
    {jS : S ⟶ X} [IsClosedImmersion jS] (hS : Set.range jS.base = (P.support : Set X))
    {jT : T ⟶ Y} [IsClosedImmersion jT] (hT : Set.range jT.base = (P_Y.support : Set Y))
    {g : T ⟶ S} (hg : jT ≫ f = g ≫ jS)
    {D : RDivisor X} {G : RDivisor Y} (hG : IsRCartierPullback f D G)
    {Θ : RDivisor S} (hΘ : D.IsRestriction jS P Θ)
    {Θ_T : RDivisor T} (hΘ_T : G.IsRestriction jT P_Y Θ_T) :
    IsRCartierPullback g Θ Θ_T := by
  classical
  haveI : IsDominant f := hf.isDominant
  haveI := hX.1.toQuasiCompact
  haveI := hY.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : CompactSpace S := jS.isClosedEmbedding.compactSpace
  haveI : CompactSpace T := jT.isClosedEmbedding.compactSpace
  obtain ⟨heq, -⟩ :=
    map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf (DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hP 1)
  have hηS : jS (genericPoint S) = P.genericPoint :=
    PrimeDivisor.map_eq_genericPoint_of_range_eq hS (genericPoint_spec S)
  have hηT : jT (genericPoint T) = P_Y.genericPoint :=
    PrimeDivisor.map_eq_genericPoint_of_range_eq hT (genericPoint_spec T)
  have hηT' : ∀ Z : irreducibleComponents T, jT (componentGenericPoint T Z) = P_Y.genericPoint :=
    fun Z => PrimeDivisor.map_eq_genericPoint_of_range_eq hT
      (isGenericPoint_componentGenericPoint_univ T Z)
  haveI : IsDominant g := by
    refine isDominant_of_map_genericPoint_eq g ?_
    apply jS.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← hg, Scheme.Hom.comp_apply, hηT, heq, hηS]
  obtain ⟨m, r, L, L', hLc, hLP, hD, hpb, hΘeq⟩ := hΘ
  choose hBS hpbS using hpb
  have hL'c : ∀ i, (L' i).IsCartier := fun i => (hpbS i).isCartier (hLc i)
  choose M hM using fun i => (hLc i).exists_isPullback (f := f)
    (map_componentGenericPoint_notMem_supp_of_isDominant f (L i))
  have hMc : ∀ i, (M i).IsCartier := fun i => (hM i).isCartier (hLc i)
  have hGeq : G = ∑ i, r i • Divisor.toRDivisor (M i) :=
    IsRCartierPullback.eq f hG ⟨m, r, L, M, hLc, hD, fun i => ⟨_, hM i⟩, rfl⟩
  have hMP : ∀ i, (M i).coeff P_Y = 0 := by
    intro i
    have h1 : IsRCartierPullback f (Divisor.toRDivisor (L i)) (Divisor.toRDivisor (M i)) :=
      ⟨1, fun _ => 1, fun _ => L i, fun _ => M i, fun _ => hLc i, by simp,
        fun _ => ⟨_, hM i⟩, by simp⟩
    have := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf h1 hP
    rw [Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, hLP i] at this
    exact_mod_cast this
  have hGP : G.coeff P_Y = 0 := by
    rw [hGeq, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hMP i]
    simp
  have hgenT : ∀ i, ∀ Z : irreducibleComponents T, jT (componentGenericPoint T Z) ∉ (M i).supp :=
    fun i Z => hηT' Z ▸ DivisorWithCoeffs.genericPoint_notMem_supp (hMP i)
  have hBe : ∀ i, ∀ Z : irreducibleComponents T,
      (jT ≫ f) (componentGenericPoint T Z) ∉ (L i).supp := fun i Z => by
    rw [Scheme.Hom.comp_apply, hηT', heq]
    exact DivisorWithCoeffs.genericPoint_notMem_supp (hLP i)
  choose N hN using fun i => (hL'c i).exists_isPullback (f := g)
    (map_componentGenericPoint_notMem_supp_of_isDominant g (L' i))
  have hcomp : ∀ i, (M i).IsPullback jT (hgenT i) (N i) := by
    intro i
    have h1 : (L i).IsPullback (jT ≫ f) (hBe i) (N i) :=
      MMP.ProgramBaseChange.divisor_isPullback_comp hg.symm (hpbS i) (hN i) (hBe i)
    obtain ⟨N', hN'⟩ := (hMc i).exists_isPullback (f := jT) (hgenT i)
    have h2 : (L i).IsPullback (jT ≫ f) (hBe i) N' :=
      MMP.ProgramBaseChange.divisor_isPullback_comp rfl (hM i) hN' (hBe i)
    rw [Divisor.IsPullback.eq (hLc i) h1 h2]
    exact hN'
  have hres : G.IsRestriction jT P_Y (∑ i, r i • Divisor.toRDivisor (N i)) :=
    ⟨m, r, M, N, hMc, hMP, hGeq, fun i => ⟨hgenT i, hcomp i⟩, rfl⟩
  obtain ⟨G₀, -, hu⟩ := RDivisor.existsUnique_isRestriction jT P_Y hT G ⟨m, r, M, hMc, hGeq⟩ hGP
  have hΘT : Θ_T = ∑ i, r i • Divisor.toRDivisor (N i) := (hu _ hΘ_T).trans (hu _ hres).symm
  exact ⟨m, r, L', N, hL'c, hΘeq, fun i => ⟨_, hN i⟩, hΘT⟩

end MMP.Flips
