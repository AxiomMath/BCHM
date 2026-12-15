module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.DominantCartierPullbackSheaf
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations
import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
# The fixed part of a birational ample model is exceptional

Let `π : X ⟶ U` be a morphism of normal projective varieties over a field `k`, `D` an
`ℝ`-Cartier divisor on `X`, and `(f, H)` an ample model of `D` over `U`, with `f : X ⤏ Y` and
`π_Y : Y ⟶ U`. Let `(W, p, q)` be a common resolution of `f`, and suppose that `W` carries an
effective divisor `F`, all of whose components are exceptional over `Y`, with `-F` ample over
`Y`. If `E ≥ 0` is an `ℝ`-divisor on `W` with `p^*D ∼_{ℝ,U} q^*H + E` and `E ≤ C` for every
`C ∈ |p^*D/U|_ℝ`, then every component of `E` is exceptional over `Y`.

## Main results

* `BCHM.RationalMap.IsAmpleModel.isExceptionalPrimeDivisor_of_mem_support`: every component of the
  fixed part `E` is exceptional over `Y`.

## Implementation notes

The pull-backs `p^*D` and `q^*H` are `ℝ`-divisors `pD`, `qH` on `W` with
`Flips.IsRCartierPullback p D pD` and `Flips.IsRCartierPullback q H qH`; linear equivalence and the
real linear system on `W` are taken along `p ≫ π : W ⟶ U`. A component of an `ℝ`-divisor is a prime
divisor in its support, and it is exceptional over `Y` in the sense of
`Flips.IsExceptionalPrimeDivisor` for `q`.

Birkar, Cascini, Hacon and McKernan take `F` an effective `ℚ`-Cartier `ℚ`-divisor with `-F` ample
over `Y`. Here `F` is an effective `ℝ`-divisor with `-F` ample over `Y` in the sense of
`Flips.IsRelativelyAmple`, a positive real combination of `q`-ample Cartier divisors; a `ℚ`-divisor
`F` with `-eF` a `q`-ample Cartier divisor for some `e ≥ 1` is the case `-F = e⁻¹ (-eF)`. The
birationality of `f` follows from the existence of the common resolution and is not a separate
hypothesis; that `f` is a map over `U`, that `π_Y` is projective and that `H` is `ℝ`-Cartier are
part of `BCHM.RationalMap.IsAmpleModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips Filter

/-- Let `f : Z ⟶ Y` and `g : Y ⟶ S` be quasi-compact, `f` dominant, `A` a `g`-ample
`ℝ`-divisor on `Y` with pull-back `G`, and `F` an `ℝ`-divisor on `Z` with `-F` `f`-ample. Then
`G - tF` is `(f ≫ g)`-ample for some `t > 0`. -/
private theorem exists_isRelativelyAmple_sub_smul
    {Z Y S : Scheme.{u}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Z ⟶ Y} [IsDominant f] [QuasiCompact f] {g : Y ⟶ S} [QuasiCompact g]
    {A : RDivisor Y} (hA : IsRelativelyAmple g A) {G : RDivisor Z}
    (hG : IsRCartierPullback f A G) {F : RDivisor Z} (hF : IsRelativelyAmple f (-F)) :
    ∃ t : ℝ, 0 < t ∧ IsRelativelyAmple (f ≫ g) (G - t • F) := by
  obtain ⟨m, r, L, hm, hr, hLamp, rfl⟩ := hA
  obtain ⟨J, s, B, hJ, hs, hBamp, hFeq⟩ := hF
  have hLc : ∀ j, (L j).IsCartier := fun j => (hLamp j).1
  let M : Fin m → Divisor Z := fun j => (L j).pullback (hLc j)
    (map_componentGenericPoint_notMem_supp_of_isDominant f (L j))
  have hG' : IsRCartierPullback f (∑ j, r j • Divisor.toRDivisor (L j))
      (∑ j, r j • Divisor.toRDivisor (M j)) :=
    ⟨m, r, L, M, hLc, rfl, fun j => ⟨_, Divisor.isPullback_pullback (hLc j) _⟩, rfl⟩
  have hGM := IsRCartierPullback.eq f hG hG'
  have hMiso : ∀ j, (M j).IsCartier ∧ Nonempty ((M j).divisorialSheaf ≅
      (Scheme.Modules.pullback f).obj (L j).divisorialSheaf) := fun j =>
    Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f (hLc j)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i j, IsRelativelyAmpleCartier (f ≫ g) (B i + n • M j) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (hBamp i).eventually_add_nsmul_of_iso_pullback (hLamp j) (hMiso j).1 (hMiso j).2.some
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hc0 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : 0 < ∑ j, r j := Finset.sum_pos (fun j _ => hr j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, s i := Finset.sum_pos (fun i _ => hs i) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = max N 1 := ⟨_, rfl⟩
  have hcN : N ≤ c := hcdef ▸ le_max_left _ _
  have hcR : (0 : ℝ) < (c : ℝ) := by rw [hcdef]; exact_mod_cast hc0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ∑ j, r j := ⟨_, rfl⟩
  obtain ⟨S', hSdef⟩ : ∃ S' : ℝ, S' = ∑ i, s i := ⟨_, rfl⟩
  rw [← hRdef] at hR
  rw [← hSdef] at hS
  refine ⟨R / ((c : ℝ) * S'), by positivity, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((c : ℝ) * S') := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  have e1 : ∀ j i, Divisor.toRDivisor (B i + c • M j) =
      Divisor.toRDivisor (B i) + (c : ℝ) • Divisor.toRDivisor (M j) := by
    intro j i
    rw [map_add, map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
  have h1 : ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i) =
      (R / ((c : ℝ) * S')) • (-F) := by
    calc ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i)
        = ∑ j, (w * r j) • ∑ i, s i • Divisor.toRDivisor (B i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      _ = (∑ j, w * r j) • ∑ i, s i • Divisor.toRDivisor (B i) := (Finset.sum_smul ..).symm
      _ = (R / ((c : ℝ) * S')) • (-F) := by
          rw [← hFeq, ← Finset.mul_sum, ← hRdef, hw]
          congr 1
          field_simp
  have h2 : ∑ j, ∑ i, (w * r j * s i) • ((c : ℝ) • Divisor.toRDivisor (M j)) = G := by
    rw [hGM]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, (w * r j * s i) • ((c : ℝ) • Divisor.toRDivisor (M j))
        = (∑ i, w * r j * s i * c) • Divisor.toRDivisor (M j) := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      _ = r j • Divisor.toRDivisor (M j) := by
          congr 1
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← hSdef, hw]
          field_simp
  have key : G - (R / ((c : ℝ) * S')) • F =
      ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i + c • M j) := by
    simp_rw [e1, smul_add, Finset.sum_add_distrib]
    rw [h1, h2, sub_eq_add_neg, ← smul_neg, add_comm]
  rw [key]
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  refine IsRelativelyAmple.sum Finset.univ_nonempty fun j _ =>
    IsRelativelyAmple.sum Finset.univ_nonempty fun i _ => ?_
  exact (hN c hcN i j).isRelativelyAmple_toRDivisor.smul
    (mul_pos (mul_pos hwpos (hr j)) (hs i))

section LinearEquivalence

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_refl (π : X ⟶ U) (A : RDivisor X) : RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun j => j.elim0, by simp⟩

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact hAB⟩

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

private theorem rLE_add {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π A' B') :
    RDivisor.RLinearlyEquivalentOver π (A + A') (B + B') := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm, h1, h2]
    abel

private theorem isCartierCombination_of_rLE {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
    IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  obtain ⟨m, r', L', hL', hB⟩ := hB
  refine ⟨m + (k + l), Fin.append r' (Fin.append r s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ i)
      · simpa using (hL i).1
  · have : A = B + (A - B) := by abel
    rw [this, hAB, hB, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

end LinearEquivalence

/-- The target of an `ℝ`-Cartier pull-back is a combination of Cartier divisors. -/
private theorem isCartierCombination_of_isRCartierPullback_target
    {Z Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (f : Z ⟶ Y) [IsDominant f] {A : RDivisor Y} {G : RDivisor Z}
    (h : IsRCartierPullback f A G) : IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, rfl, hL', rfl⟩ := h
  refine ⟨m, r, L', fun j => ?_, by simp only [toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨hB, hp⟩ := hL' j
  rw [← Divisor.IsPullback.pullback_eq (hL j) hp]
  exact (Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f
    (hL j)).1

/-- **The fixed part of a birational ample model is exceptional.** Let `π : X ⟶ U` be a morphism
of normal projective varieties over `k`, `(f, H)` an ample model of `D` over `U` with
`f : X ⤏ Y`, and `(W, p, q)` a common resolution of `f`. Suppose `W` carries an effective
`ℝ`-divisor `F`, all of whose components are exceptional over `Y`, with `-F` ample over `Y`. If
`E ≥ 0` satisfies `p^*D ∼_{ℝ,U} q^*H + E` and `E ≤ C` for every `C ∈ |p^*D/U|_ℝ`, then every
component of `E` is exceptional over `Y`. -/
@[mmp "lem_bcv_ample_model_exceptional_part"]
public theorem IsAmpleModel.isExceptionalPrimeDivisor_of_mem_support
    {k : Type u} [Field k] {X Y U W : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsNormal U]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX)
    {f : X.RationalMap Y} {D : RDivisor X} {H : RDivisor Y}
    (hf : IsAmpleModel sX sY π πY f D H)
    {p : W ⟶ X} {q : W ⟶ Y} (hW : IsCommonResolution sX sY f p q)
    {F : RDivisor W} (hF : 0 ≤ F) (hFexc : ∀ P ∈ F.support, IsExceptionalPrimeDivisor sY q P)
    (hFamp : Flips.IsRelativelyAmple q (-F))
    {pD qH : RDivisor W} (hpD : IsRCartierPullback p D pD) (hqH : IsRCartierPullback q H qH)
    {E : RDivisor W} (hE : 0 ≤ E) (hEeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) pD (qH + E))
    (hEle : ∀ C ∈ RDivisor.realLinearSystemOver (p ≫ π) pD, E ≤ C) :
    ∀ P ∈ E.support, IsExceptionalPrimeDivisor sY q P := by
  classical
  have hWn : IsNormalVariety k (p ≫ sX) := hW.isNormalVariety
  haveI hWv : Mori.IsVariety k (p ≫ sX) := hWn.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI hYv : Mori.IsVariety k sY := hf.isNormalVariety.1
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI hXv : Mori.IsVariety k sX := hX.toIsVariety
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI hUv : Mori.IsVariety k sU := hU.toIsVariety
  haveI : IsIntegral U := hUv.toIsIntegral
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian U := by
    have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
    have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
    exact ⟨⟩
  have hcomp : p ≫ π = q ≫ πY := hW.comp_eq_comp_of_isOver hf.isOver
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hX.isProjective
  haveI hπp : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  haveI hpp : IsProper p := hW.isGrothendieckProjective_fst.isProper
  haveI hqp : IsProper q := hW.isGrothendieckProjective_snd.isProper
  haveI : IsProper πY := hf.isGrothendieckProjective.isProper
  haveI : IsDominant p := hW.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hW.isBirationalMorphism_snd.isDominant
  haveI : IsProper (p ≫ π) := inferInstance
  have hUn : IsNormalVariety k sU := ⟨hUv, inferInstance⟩
  have hgs : (p ≫ π) ≫ sU = p ≫ sX := by rw [Category.assoc, hπ]
  obtain ⟨t, ht, hamp⟩ := exists_isRelativelyAmple_sub_smul (f := q) (g := πY)
    hf.isRelativelyAmple hqH hFamp
  rw [← hcomp] at hamp
  have hpDc := isCartierCombination_of_isRCartierPullback_target p hpD
  have hqHc := isCartierCombination_of_isRCartierPullback_target q hqH
  have hEcart : IsCartierCombination E :=
    isCartierCombination_of_rLE (rLE_congr (rLE_symm hEeq) (by abel))
      (isCartierCombination_sub hpDc hqHc)
  obtain ⟨δ0, hδ0, hδ⟩ := exists_pos_isRelativelyAmple_add_sum_smul k (p ≫ sX) sU hWn hUn
    (p ≫ π) hgs hamp (ι := Unit) (fun _ => E) (fun _ => hEcart)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (δ0 / 2) (1 / 2) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := by
    have : δ ≤ 1 / 2 := hδdef ▸ min_le_right _ _
    linarith
  have hδ2 : δ < δ0 := by
    have : δ ≤ δ0 / 2 := hδdef ▸ min_le_left _ _
    linarith
  have hA : IsRelativelyAmple (p ≫ π) (qH - t • F + δ • E) := by
    have := hδ (fun _ => δ) (fun _ => by rw [abs_of_pos hδpos]; exact hδ2)
    simpa using this
  have hUq : Mori.IsQuasiProjectiveVariety k sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU
  have hne : ∀ P : E.support, ((P : Mori.PrimeDivisor W).support : Set W).Nonempty := by
    intro P
    refine ⟨(P : Mori.PrimeDivisor W).genericPoint, ?_⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨CA, hCA, havoid⟩ :=
    IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp
      (π := p ≫ π) hWn hUq hgs hA (ι := E.support)
      (fun P => ((P : Mori.PrimeDivisor W).support : Set W)) hne
  have hC0 : 0 ≤ CA + t • F + (1 - δ) • E := by
    intro P
    have h1 : 0 ≤ CA P := hCA.1 P
    have h2 : 0 ≤ F P := hF P
    have h3 : 0 ≤ E P := hE P
    have h4 : 0 ≤ 1 - δ := by linarith
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply]
    positivity
  have hCeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) (CA + t • F + (1 - δ) • E) pD := by
    have h1 := rLE_add hCA.2 (rLE_refl (p ≫ π) (t • F + (1 - δ) • E))
    have h2 : RDivisor.RLinearlyEquivalentOver (p ≫ π) (CA + t • F + (1 - δ) • E) (qH + E) :=
      rLE_congr h1 (by module)
    exact rLE_trans h2 (rLE_symm hEeq)
  have hle := hEle _ ⟨hC0, hCeq⟩
  intro P hP
  have hEP : 0 < E P := lt_of_le_of_ne (hE P) (Ne.symm (Finsupp.mem_support_iff.1 hP))
  have hCAP : CA P = 0 := by
    by_contra hne0
    exact havoid ⟨P, hP⟩ (DivisorWithCoeffs.support_subset_supp (D := CA) (E := P) hne0)
  have hleP := hle P
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hCAP] at hleP
  have hFP : F P ≠ 0 := by
    intro h0
    rw [h0] at hleP
    nlinarith
  exact hFexc P (Finsupp.mem_support_iff.2 hFP)

end MMP.BCHM.RationalMap
