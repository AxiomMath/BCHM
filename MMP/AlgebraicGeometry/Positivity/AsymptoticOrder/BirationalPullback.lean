module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary
import all MMP.AlgebraicGeometry.Singularities.CrepantBoundary
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderLinear
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderNonneg
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RationalLinearSystemPullback

/-!
# Asymptotic orders under a birational pull-back

Let `π : Y ⟶ X` be a proper birational morphism of normal varieties over a field `k`, `D` an
`ℝ`-Cartier divisor on `X` with pull-back `π^*D`, and `G ≥ 0` an `ℝ`-Cartier divisor on `Y`
with `π_* G = 0`. A divisor `(Y', g, E)` over `Y` gives the divisor `(Y', π ∘ g, E)` over `X`, and
the asymptotic order of `π^*D + G` along `(Y', g, E)` is
`o_{(Y',g,E)}(π^*D + G) = o_{(Y',π∘g,E)}(D) + ord_{(Y',g,E)}(G)`.

The effective `ℚ`-representatives of `π^*D + G` are exactly the divisors `π^*D' + G` with
`D' ∈ |D|_ℚ`, and `ord_{(Y',g,E)}(π^*D') = ord_{(Y',π∘g,E)}(D')` since `g^*π^* = (π ∘ g)^*`.
Taking the infimum over `D'` gives
`o_{(Y',g,E)}(π^*D + G) = o_{(Y',π∘g,E)}(D) + ord_{(Y',g,E)}(G)`, both sides being `+∞` when
`|D|_ℚ` is empty.

## Main results

* `Mori.DivisorOver.asymptoticOrder_add_of_isRCartierPullback`:
  `o_{(Y',g,E)}(π^*D + G) = o_{(Y',π∘g,E)}(D) + ord_{(Y',g,E)}(G)`.

## Implementation notes

Nakayama proves `o_{(Y',g,E)}(π^*D + G) = o_{(Y',π∘g,E)}(D) + ord_{(Y',g,E)}(G)` for smooth
projective complex varieties. Computing the `ℚ`-representatives of `π^*D + G` uses only that `X`
and `Y` are normal varieties over a field `k`, that `π` is proper and birational, and that `D` and
`G` are `ℝ`-Cartier, and `asymptoticOrder_add_of_isRCartierPullback` assumes nothing more. On a
smooth variety every `ℝ`-divisor is `ℝ`-Cartier, and `π` is proper because `Y` is proper and `X`
separated. `G` must be `ℝ`-Cartier, since `Mori.DivisorOver.ord` assigns `0` to a divisor without a
pull-back.

With `sX : X ⟶ Spec k` the structure morphism of `X`, the variety `Y` has structure morphism
`π ≫ sX`, so a divisor over `Y` is a `Mori.DivisorOver k (π ≫ sX)`, and `(Y', π ∘ g, E)` is
`Mori.IsPair.compDivisorOver π hY hπ E`. The pull-back `π^*D` is a divisor `P` with
`Flips.IsRCartierPullback π D P`, and `π_*` is the birational transform
`Mori.RationalMap.transformDivisor` along `π`. The real number `ord_{(Y',g,E)}(G)` enters `ℝ≥0∞` as
`ENNReal.ofReal (E.ord G)`; it is nonnegative because `G ≥ 0` is `ℝ`-Cartier, so `ENNReal.ofReal`
does not truncate it.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), §III.1
-/

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Mori.DivisorOver

section Aux

private theorem cc_add {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {D E : RDivisor X}
    (hD : MMP.Flips.IsCartierCombination D)
    (hE : MMP.Flips.IsCartierCombination E) : MMP.Flips.IsCartierCombination (D + E) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hE
  refine ⟨m + m', Fin.append r r', Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => (Fin.append L L' j).IsCartier)
      (fun i => ?_) (fun i => ?_) j
    · simpa using hL i
    · simpa using hL' i
  · simp [Fin.sum_univ_add]

private theorem cc_smul {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {D : RDivisor X}
    (hD : MMP.Flips.IsCartierCombination D) (c : ℝ) :
    MMP.Flips.IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  exact ⟨m, c • r, L, hL, by simp [Finset.smul_sum, smul_smul]⟩

private theorem cc_zero {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] :
    MMP.Flips.IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩

private theorem cc_principal {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (φ : (RationalFunctions X)ˣ) :
    MMP.Flips.IsCartierCombination (Divisor.toRDivisor (principalDivisor φ)) :=
  ⟨1, ![1], ![principalDivisor φ], fun j => by
        fin_cases j; exact Divisor.isCartier_principalDivisor φ, by simp; rfl⟩

private theorem cc_of_qLinearlyEquivalent {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {D D' : RDivisor X}
    (hD : MMP.Flips.IsCartierCombination D) (h : D'.QLinearlyEquivalent D) :
    MMP.Flips.IsCartierCombination D' := by
  obtain ⟨n, q, φ, h⟩ := h
  have : D' = D + ∑ i, (q i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) := by
    rw [← h]; abel
  rw [this]
  refine cc_add hD ?_
  refine Finset.sum_induction _ MMP.Flips.IsCartierCombination
    (fun a b => cc_add) cc_zero ?_
  intro i _
  exact cc_smul (cc_principal _) _

private theorem cc_of_isRCartierPullback_left {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {π : Y ⟶ X} {D : RDivisor X}
    {P : RDivisor Y} (h : MMP.Flips.IsRCartierPullback π D P) :
    MMP.Flips.IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, hD⟩

private theorem cc_of_isRCartierPullback_right {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {π : Y ⟶ X} {D : RDivisor X}
    {P : RDivisor Y} (h : MMP.Flips.IsRCartierPullback π D P) :
    MMP.Flips.IsCartierCombination P := by
  obtain ⟨m, r, L, L', hL, -, hpb, hP⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), hP⟩

private theorem ord_eq_coeff_of_isRCartierPullback {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] (E : DivisorOver k sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : RDivisor X} {G : RDivisor E.Y} (hG : MMP.Flips.IsRCartierPullback E.f D G) :
    E.ord D = G.coeff E.E := by
  classical
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G := ⟨G, hG⟩
  unfold ord
  rw [dif_pos h, MMP.Flips.IsRCartierPullback.eq E.f h.choose_spec hG]

private theorem ord_eq_zero_of_not_exists {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] (E : DivisorOver k sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : RDivisor X} (h : ¬ ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G) :
    E.ord D = 0 := by
  classical
  unfold ord
  rw [dif_neg h]

private theorem ord_eq_ord_compDivisorOver {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {π : Y ⟶ X}
    (hY : IsNormalVariety k (π ≫ sX)) (hπ : IsBirationalMorphism π)
    (E : DivisorOver k (π ≫ sX)) {D : RDivisor X} {P : RDivisor Y}
    (h : MMP.Flips.IsRCartierPullback π D P) :
    E.ord P = (IsPair.compDivisorOver π hY hπ E).ord D := by
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsDominant π := hπ.isDominant
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ π ≫ sX)
  haveI : IsLocallyNoetherian (IsPair.compDivisorOver π hY hπ E).Y :=
    (IsPair.compDivisorOver π hY hπ E).isLocallyNoetherian
  haveI : IsNormal (IsPair.compDivisorOver π hY hπ E).Y :=
    (IsPair.compDivisorOver π hY hπ E).isNormal
  by_cases hex : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f P G
  · obtain ⟨G, hG⟩ := hex
    have hG' : MMP.Flips.IsRCartierPullback (E.f ≫ π) D G :=
      (MMP.Flips.IsRCartierPullback.comp_iff h).2 hG
    rw [ord_eq_coeff_of_isRCartierPullback E hG]
    exact (ord_eq_coeff_of_isRCartierPullback (IsPair.compDivisorOver π hY hπ E)
      (G := G) hG').symm
  · rw [ord_eq_zero_of_not_exists E hex]
    symm
    refine ord_eq_zero_of_not_exists (IsPair.compDivisorOver π hY hπ E) ?_
    rintro ⟨G, hG⟩
    exact hex ⟨G, (MMP.Flips.IsRCartierPullback.comp_iff h).1 hG⟩

end Aux

/-- **Asymptotic orders under a birational pull-back.** Let `π : Y ⟶ X` be a proper birational
morphism of normal varieties over `k`, `D` an `ℝ`-divisor on `X` with pull-back `P = π^*D`,
`G ≥ 0` an `ℝ`-Cartier divisor on `Y` with `π_* G = 0`, and `E = (Y', g, E)` a divisor over `Y`.
Then `o_E(P + G) = o_{(Y', π ∘ g, E)}(D) + ord_E(G)`. -/
@[mmp "lem_nak_order_pullback_exceptional"]
public theorem asymptoticOrder_add_of_isRCartierPullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {π : Y ⟶ X} (hY : IsNormalVariety k (π ≫ sX)) [IsProper π]
    (hπ : IsBirationalMorphism π) {D : RDivisor X} {P : RDivisor Y}
    (hP : MMP.Flips.IsRCartierPullback π D P) {G : RDivisor Y} (hG : 0 ≤ G)
    (hGc : MMP.Flips.IsCartierCombination G)
    (hπG : RationalMap.transformDivisor (X := Y) π.toRationalMap G = 0)
    (E : DivisorOver k (π ≫ sX)) :
    E.asymptoticOrder (P + G) =
      (IsPair.compDivisorOver π hY hπ E).asymptoticOrder D + ENNReal.ofReal (E.ord G) := by
  classical
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsDominant π := hπ.isDominant
  set E' := IsPair.compDivisorOver π hY hπ E with hE'
  have hDc : MMP.Flips.IsCartierCombination D := cc_of_isRCartierPullback_left hP
  have step : ∀ {D' : RDivisor X} {P' : RDivisor Y}, 0 ≤ D' →
      MMP.Flips.IsRCartierPullback π D' P' →
      ENNReal.ofReal (E.ord (P' + G)) = ENNReal.ofReal (E'.ord D') + ENNReal.ofReal (E.ord G) := by
    intro D' P' hD' hP'
    have hlin := ord_smul_add_smul E (cc_of_isRCartierPullback_right hP') hGc 1 1
    simp only [one_smul, one_mul] at hlin
    rw [hlin, ord_eq_ord_compDivisorOver hY hπ E hP']
    exact ENNReal.ofReal_add (ord_nonneg E' hD') (ord_nonneg E hG)
  unfold asymptoticOrder
  rw [MMP.Mori.RDivisor.rationalLinearSystem_add_eq_of_isRCartierPullback hX hY hπ hP hG hπG]
  simp only [ENNReal.iInf_add]
  apply le_antisymm
  · refine le_iInf₂ fun D' hD' => ?_
    have hcc : MMP.Flips.IsCartierCombination D' := cc_of_qLinearlyEquivalent hDc hD'.2
    obtain ⟨P', hP', -⟩ := MMP.Flips.existsUnique_isRCartierPullback π hcc
    refine (iInf₂_le (P' + G) ⟨D', hD', P', hP', rfl⟩).trans_eq ?_
    exact step hD'.1 hP'
  · refine le_iInf₂ fun D'' hD'' => ?_
    obtain ⟨D', hD', P', hP', rfl⟩ := hD''
    refine (iInf₂_le D' hD').trans_eq ?_
    exact (step hD'.1 hP').symm

end MMP.Mori.DivisorOver
