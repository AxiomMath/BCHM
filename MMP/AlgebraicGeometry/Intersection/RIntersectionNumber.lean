module

public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# Intersection numbers of `ℝ`-Cartier divisors with proper curves

Let `X` be a normal locally noetherian scheme over a field `k` and `C ⊆ X` a proper curve. For an
`ℝ`-Cartier divisor `D = ∑ⱼ rⱼ Lⱼ`, the intersection number `D · C = ∑ⱼ rⱼ deg_C 𝒪_X(Lⱼ)` does not
depend on the presentation (`MMP.Flips.IsRIntersectionNumber.eq_and_linear`).
`MMP.Flips.HasIntersectionNumber sX D C x` says that `D · C = x` for some presentation of `D`;
it is the presentation-free form in which intersection numbers are used below. It is unique and
`ℝ`-linear in `D`, every `ℝ`-Cartier divisor has one, and relative nefness is the nonnegativity
of these numbers on contracted curves.

For a morphism `g : W ⟶ T` and an `ℝ`-Cartier pull-back `G'` of `G` along `g`, the projection
formula `G' · C = [κ(C) : κ(g(C))] (G · g(C))` holds when `g(C)` is a proper curve, and
`G' · C = 0` otherwise. Relatively ample divisors are positive on contracted curves, and on a
smooth scheme a divisor has intersection number `0` with every proper curve missing its support.
Combining these gives the sign of `p^*D - q^*D_Y` on the curves of a common resolution
`X ← W → Y` contracted over a base `Z`, when `-D` is positive on the curves contracted by
`f : X ⟶ Z` and `D_Y` is positive on the curves contracted by `f_Y : Y ⟶ Z`.

Finally, a rational map `φ : X ⤏ Y` over `Z` whose two structure morphisms are isomorphisms over
an open `U ⊆ Z` is defined on `f⁻¹(U)`, where it is `f_Y⁻¹ ∘ f`.

## Main definitions

* `MMP.Flips.HasIntersectionNumber`: `D · C = x`, computed with some presentation of `D`.

## Main results

* `MMP.Flips.HasIntersectionNumber.unique`, `MMP.Flips.HasIntersectionNumber.smul_add_smul`:
  the intersection number is well defined and linear.
* `MMP.Flips.IsCartierCombination.exists_hasIntersectionNumber`: an `ℝ`-Cartier divisor has an
  intersection number with every proper curve.
* `MMP.Flips.isRelativelyNef_iff_hasIntersectionNumber`: relative nefness in terms of
  intersection numbers.
* `MMP.Flips.IsRCartierPullback.hasIntersectionNumber`: the projection formula.
* `MMP.Flips.IsRelativelyAmple.pos_of_hasIntersectionNumber`: relatively ample divisors are
  positive on contracted curves.
* `MMP.Flips.HasIntersectionNumber.eq_zero_of_disjoint`: on a smooth scheme, `D · C = 0` when `C`
  misses the support of `D`.
* `MMP.Flips.IsRCartierPullback.hasIntersectionNumber_sub_nonpos`: the sign of `p^*D - q^*D_Y` on
  curves contracted over the base.
* `AlgebraicGeometry.Scheme.RationalMap.exists_partialMap_of_isIso_morphismRestrict`: a rational
  map over `Z` is defined where both structure morphisms are isomorphisms.

## Implementation notes

The positivity of relatively ample divisors rests on `MMP.Flips.relativelyAmple_basics`, which
is stated over an algebraically closed field of characteristic zero and for schemes in
`Scheme.{0}`; the corresponding results here are stated in that setting. Everything else holds
over any field and in any universe.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], §2
* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section IntersectionNumber

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- `x` is the intersection number `D · C` of the `ℝ`-divisor `D` with the proper curve `C`,
computed with some presentation `D = ∑ⱼ rⱼ Lⱼ` of `D` by Cartier divisors. -/
def HasIntersectionNumber (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] (D : RDivisor X)
    (C : ProperCurve sX) (x : ℝ) : Prop :=
  ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X), IsRIntersectionNumber k sX D r L C x

variable {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] {D D₁ D₂ : RDivisor X} {C : ProperCurve sX}
  {x x' x₁ x₂ : ℝ}

/-- The intersection number does not depend on the presentation. -/
theorem HasIntersectionNumber.unique (h : HasIntersectionNumber sX D C x)
    (h' : HasIntersectionNumber sX D C x') : x = x' := by
  obtain ⟨m, r, L, h⟩ := h
  obtain ⟨m', r', L', h'⟩ := h'
  exact (IsRIntersectionNumber.eq_and_linear k sX C).1 D r L r' L' x x' h h'

/-- The intersection number is `ℝ`-linear in the divisor. -/
theorem HasIntersectionNumber.smul_add_smul (h₁ : HasIntersectionNumber sX D₁ C x₁)
    (h₂ : HasIntersectionNumber sX D₂ C x₂) (a b : ℝ) :
    HasIntersectionNumber sX (a • D₁ + b • D₂) C (a * x₁ + b * x₂) := by
  obtain ⟨m, r, L, h₁⟩ := h₁
  obtain ⟨m', r', L', h₂⟩ := h₂
  exact ⟨_, _, _, (IsRIntersectionNumber.eq_and_linear k sX C).2 D₁ D₂ r L r' L' x₁ x₂ a b h₁ h₂⟩

/-- The zero divisor has intersection number `0`. -/
theorem hasIntersectionNumber_zero (C : ProperCurve sX) : HasIntersectionNumber sX 0 C 0 :=
  ⟨0, Fin.elim0, Fin.elim0, isRIntersectionNumber_zero C⟩

/-- The intersection number is additive. -/
theorem HasIntersectionNumber.add (h₁ : HasIntersectionNumber sX D₁ C x₁)
    (h₂ : HasIntersectionNumber sX D₂ C x₂) : HasIntersectionNumber sX (D₁ + D₂) C (x₁ + x₂) := by
  simpa using h₁.smul_add_smul h₂ 1 1

/-- The intersection number of a difference. -/
theorem HasIntersectionNumber.sub (h₁ : HasIntersectionNumber sX D₁ C x₁)
    (h₂ : HasIntersectionNumber sX D₂ C x₂) : HasIntersectionNumber sX (D₁ - D₂) C (x₁ - x₂) := by
  simpa [sub_eq_add_neg] using h₁.smul_add_smul h₂ 1 (-1)

/-- The intersection number is homogeneous. -/
theorem HasIntersectionNumber.smul (h : HasIntersectionNumber sX D C x) (c : ℝ) :
    HasIntersectionNumber sX (c • D) C (c * x) := by
  simpa using h.smul_add_smul (hasIntersectionNumber_zero C) c 0

/-- The intersection number changes sign with the divisor. -/
theorem HasIntersectionNumber.neg (h : HasIntersectionNumber sX D C x) :
    HasIntersectionNumber sX (-D) C (-x) := by
  simpa using h.smul (-1)

/-- The intersection number of a finite real combination is the combination of the intersection
numbers. -/
theorem hasIntersectionNumber_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (D : ι → RDivisor X)
    (x : ι → ℝ) (h : ∀ i ∈ s, HasIntersectionNumber sX (D i) C (x i)) :
    HasIntersectionNumber sX (∑ i ∈ s, c i • D i) C (∑ i ∈ s, c i * x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasIntersectionNumber_zero C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).smul_add_smul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (c a) 1

/-- An `ℝ`-Cartier divisor has an intersection number with every proper curve. -/
theorem IsCartierCombination.exists_hasIntersectionNumber (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ x, HasIntersectionNumber sX D C x := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  exact ⟨_, m, r, L, isRIntersectionNumber_sum_degreeOn k sX C r L hL⟩

/-- An `ℝ`-divisor is nef over `Y` if and only if it is `ℝ`-Cartier and has nonnegative
intersection number with every proper curve contracted to a point of `Y`. -/
theorem isRelativelyNef_iff_hasIntersectionNumber {Y : Scheme.{u}} (f : X ⟶ Y) :
    IsRelativelyNef k sX f D ↔ IsCartierCombination D ∧
      ∀ C : ProperCurve sX, C.IsContractedBy f → ∀ x, HasIntersectionNumber sX D C x → 0 ≤ x := by
  constructor
  · rintro ⟨m, r, L, hL, rfl, hnn⟩
    refine ⟨⟨m, r, L, hL, rfl⟩, fun C hC x hx => ?_⟩
    have h0 := isRIntersectionNumber_sum_degreeOn k sX C r L hL
    rw [hx.unique ⟨m, r, L, h0⟩]
    exact hnn C hC _ h0
  · rintro ⟨⟨m, r, L, hL, rfl⟩, h⟩
    exact ⟨m, r, L, hL, rfl, fun C hC x hx => h C hC x ⟨m, r, L, hx⟩⟩

end IntersectionNumber

section Cartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {D D₁ D₂ : RDivisor X}

/-- The negative of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
theorem IsCartierCombination.neg (h : IsCartierCombination D) : IsCartierCombination (-D) := by
  simpa using h.smul (-1)

/-- A difference of `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
theorem IsCartierCombination.sub (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) :
    IsCartierCombination (D₁ - D₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- An `ℝ`-Cartier pull-back is `ℝ`-Cartier. -/
theorem IsRCartierPullback.isCartierCombination_pullback {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] {f : Y ⟶ X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => (hpb j).snd.isCartier (hL j), rfl⟩

end Cartier

section Pullback

variable {k : Type u} [Field k] {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
  [IsNormal W] [CompactSpace W] [IsLocallyNoetherian T] [IsNormal T] {sW : W ⟶ Spec (.of k)}
  {sT : T ⟶ Spec (.of k)} [QuasiCompact sW] [IsSeparated sT] [LocallyOfFiniteType sT]
  [QuasiCompact sT] {g : W ⟶ T} {G : RDivisor T} {G' : RDivisor W}

/-- The pull-back of a Cartier divisor has degree zero on a proper curve whose image is not a
proper curve. -/
private theorem degreeOn_eq_zero_of_isPullback (hg : g ≫ sT = sW) {L : Divisor T}
    (hL : L.IsCartier) {hB : ∀ Z : irreducibleComponents W, g (componentGenericPoint W Z) ∉ L.supp}
    {L' : Divisor W} (h : L.IsPullback g hB L') (hL' : L'.IsCartier) (C : ProperCurve sW)
    (hc : ¬ IsProperCurve sT (g C.point)) : L'.degreeOn k sW C.ι C.dim_le hL' = 0 := by
  obtain rfl := h.pullback_eq hL
  rw [Divisor.degreeOn_pullback_eq_degree_pushforward g hg hL hB C, OneCycle.pushforward_cycle,
    cyclePushforwardOfPoint, dif_neg hc]
  simp

/-- **The projection formula for `ℝ`-Cartier pull-backs.** If `g(C)` is the proper curve `Γ`,
then `G' · C = [κ(C) : κ(Γ)] (G · Γ)`. -/
theorem IsRCartierPullback.hasIntersectionNumber (hg : g ≫ sT = sW)
    (h : IsRCartierPullback g G G') (C : ProperCurve sW) (Γ : ProperCurve sT)
    (hΓ : g C.point = Γ.point) {y : ℝ} (hy : HasIntersectionNumber sT G Γ y) :
    HasIntersectionNumber sW G' C (residueFieldDegree g C.point * y) := by
  obtain ⟨m, r, L₀, L₁, hL₀, hGeq, hpb, rfl⟩ := h
  choose hB hpbj using hpb
  have hL₁ : ∀ j, (L₁ j).IsCartier := fun j => (hpbj j).isCartier (hL₀ j)
  obtain ⟨_, _, _, hy⟩ := hy
  refine ⟨m, r, L₁, ?_⟩
  convert isRIntersectionNumber_sum_degreeOn k sW C r L₁ hL₁ using 1
  rw [eq_sum_degreeOn_of_isRIntersectionNumber k sT Γ r L₀ hL₀ hGeq hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MMP.Fourfold.degreeOn_eq_mul_of_isPullback g hg (hL₀ j) (hpbj j) (hL₁ j) C Γ hΓ]
  ring

/-- If `g(C)` is not a proper curve, then `G' · C = 0`. -/
theorem IsRCartierPullback.hasIntersectionNumber_zero (hg : g ≫ sT = sW)
    (h : IsRCartierPullback g G G') (C : ProperCurve sW) (hc : ¬ IsProperCurve sT (g C.point)) :
    HasIntersectionNumber sW G' C 0 := by
  obtain ⟨m, r, L₀, L₁, hL₀, -, hpb, rfl⟩ := h
  choose hB hpbj using hpb
  have hL₁ : ∀ j, (L₁ j).IsCartier := fun j => (hpbj j).isCartier (hL₀ j)
  refine ⟨m, r, L₁, ?_⟩
  convert isRIntersectionNumber_sum_degreeOn k sW C r L₁ hL₁ using 1
  refine (Finset.sum_eq_zero fun j _ => ?_).symm
  rw [degreeOn_eq_zero_of_isPullback hg (hL₀ j) (hpbj j) (hL₁ j) C hc]
  simp

/-- **Sign of a pull-back on a contracted curve.** Let `u : T ⟶ V` be a morphism such that
`s · (G · Γ) > 0` for every proper curve `Γ ⊆ T` contracted by `u`. Then `s · (G' · C) ≥ 0` for
every proper curve `C ⊆ W` contracted by `g ≫ u`, and `s · (G' · C) > 0` if moreover `g(C)` is a
proper curve and `κ(C)` is a finite extension of `κ(g(C))`. -/
private theorem IsRCartierPullback.sign [IsProper g] (hg : g ≫ sT = sW) {V : Scheme.{u}}
    {u : T ⟶ V} (h : IsRCartierPullback g G G') (s : ℝ)
    (hpos : ∀ Γ : ProperCurve sT, Γ.IsContractedBy u →
      ∀ y, HasIntersectionNumber sT G Γ y → 0 < s * y)
    (C : ProperCurve sW) (hC : C.IsContractedBy (g ≫ u)) :
    (∀ a, HasIntersectionNumber sW G' C a → 0 ≤ s * a) ∧
      (IsProperCurve sT (g C.point) → residueFieldDegree g C.point ≠ 0 →
        ∀ a, HasIntersectionNumber sW G' C a → 0 < s * a) := by
  by_cases hc : IsProperCurve sT (g C.point)
  · let Γ : ProperCurve sT := ⟨g C.point, hc⟩
    have hΓc : Γ.IsContractedBy u := by
      intro y hy
      have hsub : closure ({g C.point} : Set T) ⊆ g '' closure ({C.point} : Set W) :=
        closure_minimal (Set.singleton_subset_iff.2 ⟨C.point, subset_closure rfl, rfl⟩)
          (g.isClosedMap _ isClosed_closure)
      obtain ⟨z, hz, rfl⟩ := hsub hy
      simpa only [Scheme.Hom.comp_apply] using hC z hz
    obtain ⟨y, hy⟩ := h.isCartierCombination.exists_hasIntersectionNumber Γ
    have hsy := hpos Γ hΓc y hy
    have hI := h.hasIntersectionNumber hg C Γ rfl hy
    refine ⟨fun a ha => ?_, fun _ hd a ha => ?_⟩
    · rw [ha.unique hI, mul_left_comm]
      exact mul_nonneg (Nat.cast_nonneg _) hsy.le
    · rw [ha.unique hI, mul_left_comm]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) hsy
  · refine ⟨fun a ha => ?_, fun hc' => absurd hc' hc⟩
    rw [ha.unique (h.hasIntersectionNumber_zero hg C hc), mul_zero]

end Pullback

section Ample

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y Z : Scheme.{0}}
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {sY : Y ⟶ Spec (.of k)}
  {sZ : Z ⟶ Spec (.of k)} [QuasiCompact sY] [IsLocallyNoetherian Z] [IsNormal Z] {A : RDivisor Y}

/-- An `f`-ample `ℝ`-divisor has positive intersection number with every proper curve contracted
by `f`. -/
theorem IsRelativelyAmple.pos_of_hasIntersectionNumber (hY : IsNormalVariety k sY)
    (hZ : IsNormalVariety k sZ) (f : Y ⟶ Z) [IsProper f] (hf : f ≫ sZ = sY)
    (hA : IsRelativelyAmple f A) (C : ProperCurve sY) (hC : C.IsContractedBy f) {x : ℝ}
    (hx : HasIntersectionNumber sY A C x) : 0 < x := by
  obtain ⟨m, r, Ls, hm, hr, hL, hAeq⟩ := hA
  have hc := (relativelyAmple_basics sY sZ hY hZ f hf).2.2.1
  obtain ⟨_, _, _, hx⟩ := hx
  rw [eq_sum_degreeOn_of_isRIntersectionNumber k sY C r Ls (fun j => (hL j).1) hAeq hx]
  exact Finset.sum_pos (fun j _ => mul_pos (hr j) (by
    exact_mod_cast hc _ (hL j) _ C hC _
      (isCartierIntersectionNumber_degreeOn k sY C _ _))) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- An `f`-anti-ample `ℝ`-divisor has negative intersection number with every proper curve
contracted by `f`. -/
theorem IsRelativelyAntiAmple.neg_of_hasIntersectionNumber (hY : IsNormalVariety k sY)
    (hZ : IsNormalVariety k sZ) (f : Y ⟶ Z) [IsProper f] (hf : f ≫ sZ = sY)
    (hA : IsRelativelyAntiAmple f A) (C : ProperCurve sY) (hC : C.IsContractedBy f) {x : ℝ}
    (hx : HasIntersectionNumber sY A C x) : x < 0 :=
  neg_pos.1 (IsRelativelyAmple.pos_of_hasIntersectionNumber hY hZ f hf hA C hC hx.neg)

end Ample

section Estimate

variable {k : Type u} [Field k] {W X Y Z : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
  [IsNormal W] [CompactSpace W] [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] {sW : W ⟶ Spec (.of k)} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
  [QuasiCompact sW] [IsSeparated sX] [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sY]
  [LocallyOfFiniteType sY] [QuasiCompact sY]

/-- **The sign of `E = p^*D - q^*D_Y` on a curve contracted over `Z`.** Let `p : W ⟶ X` and
`q : W ⟶ Y` be proper with `p ≫ f = q ≫ f_Y`. If `D` is negative on the curves contracted by `f`
and `D_Y` is positive on the curves contracted by `f_Y`, then `E` is nonpositive on every proper
curve contracted by `p ≫ f`, and negative if its image in `X` or in `Y` is a proper curve over
which the residue field extension is finite. -/
theorem IsRCartierPullback.hasIntersectionNumber_sub_nonpos {p : W ⟶ X} {q : W ⟶ Y} [IsProper p]
    [IsProper q] (hp : p ≫ sX = sW) (hq : q ≫ sY = sW) {f : X ⟶ Z} {fY : Y ⟶ Z}
    (hh : p ≫ f = q ≫ fY) {D : RDivisor X} {DY : RDivisor Y} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p D pD) (hqD : IsRCartierPullback q DY qD)
    (hXneg : ∀ Γ : ProperCurve sX, Γ.IsContractedBy f →
      ∀ y, HasIntersectionNumber sX D Γ y → y < 0)
    (hYpos : ∀ Γ : ProperCurve sY, Γ.IsContractedBy fY →
      ∀ y, HasIntersectionNumber sY DY Γ y → 0 < y)
    (C : ProperCurve sW) (hC : C.IsContractedBy (p ≫ f)) :
    (∀ e, HasIntersectionNumber sW (pD - qD) C e → e ≤ 0) ∧
      (IsProperCurve sX (p C.point) → residueFieldDegree p C.point ≠ 0 →
        ∀ e, HasIntersectionNumber sW (pD - qD) C e → e < 0) ∧
      (IsProperCurve sY (q C.point) → residueFieldDegree q C.point ≠ 0 →
        ∀ e, HasIntersectionNumber sW (pD - qD) C e → e < 0) := by
  obtain ⟨hp1, hp2⟩ := hpD.sign hp (-1)
    (fun Γ hΓ y hy => by linarith [hXneg Γ hΓ y hy]) C hC
  obtain ⟨hq1, hq2⟩ := hqD.sign hq 1
    (fun Γ hΓ y hy => by linarith [hYpos Γ hΓ y hy]) C (hh ▸ hC)
  obtain ⟨a, ha⟩ := hpD.isCartierCombination_pullback.exists_hasIntersectionNumber C
  obtain ⟨b, hb⟩ := hqD.isCartierCombination_pullback.exists_hasIntersectionNumber C
  have key : ∀ e, HasIntersectionNumber sW (pD - qD) C e → e = a - b :=
    fun e he => he.unique (ha.sub hb)
  have h1 := hp1 a ha
  have h2 := hq1 b hb
  refine ⟨fun e he => ?_, fun hc hd e he => ?_, fun hc hd e he => ?_⟩
  · linarith [key e he]
  · linarith [key e he, hp2 hc hd a ha]
  · linarith [key e he, hq2 hc hd b hb]

end Estimate

section Disjoint

variable {k : Type u} [Field k] {W : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W]
  {sW : W ⟶ Spec (.of k)} [QuasiCompact sW]

/-- On a smooth scheme, an `ℝ`-divisor has intersection number `0` with every proper curve
missing its support. -/
theorem HasIntersectionNumber.eq_zero_of_disjoint (hsm : IsSmoothScheme sW) {A : RDivisor W}
    (C : ProperCurve sW) (hC : ∀ c : C.scheme, C.ι c ∉ A.supp) {x : ℝ}
    (hx : HasIntersectionNumber sW A C x) : x = 0 := by
  classical
  obtain ⟨_, _, _, hx⟩ := hx
  let e := A.support.equivFin
  let P : Fin A.support.card → Mori.PrimeDivisor W := fun j => (e.symm j : _)
  let PD : Fin A.support.card → Divisor W := fun j => Finsupp.single (P j) 1
  have hL : ∀ j, (PD j).IsCartier := fun j => MMP.Fourfold.isCartier_of_isSmoothScheme hsm _
  have hterm : ∀ Q : Mori.PrimeDivisor W,
      A Q • Divisor.toRDivisor (Finsupp.single Q (1 : ℤ) : Divisor W) =
        Finsupp.single Q (A Q) := by
    intro Q
    ext Q'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : Q = Q'
    · subst hQ
      simp [DivisorWithCoeffs.coeff_apply]
    · simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, hQ]
  have hAeq : A = ∑ j, A (P j) • Divisor.toRDivisor (PD j) := by
    rw [Equiv.sum_comp e.symm (fun Q : A.support => A Q •
      Divisor.toRDivisor (Finsupp.single (Q : Mori.PrimeDivisor W) (1 : ℤ) : Divisor W)),
      Finset.sum_coe_sort A.support (fun Q => A Q •
        Divisor.toRDivisor (Finsupp.single Q (1 : ℤ) : Divisor W))]
    simp_rw [hterm]
    exact (Finsupp.sum_single A).symm
  rw [eq_sum_degreeOn_of_isRIntersectionNumber k sW C _ _ hL hAeq hx]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsub : ∀ c : C.scheme, C.ι c ∉ (PD j).supp := by
    intro c hmem
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    obtain rfl : P j = E := by
      by_contra h
      exact hE (DivisorWithCoeffs.coeff_single_of_ne h _)
    exact hC c (DivisorWithCoeffs.mem_supp_iff.mpr
      ⟨P j, Finsupp.mem_support_iff.mp (e.symm j).2, hxE⟩)
  rw [(MMP.Threefold.Mori.degreeOn_nonneg_and_eq_zero_iff sW C.ι C.dim_le _ (hL j)
    (Finsupp.single_nonneg.mpr zero_le_one) ⟨genericPoint C.scheme, hsub _⟩).2.mpr hsub]
  simp

end Disjoint

end MMP.Flips

namespace MMP.Mori.ProperCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- A proper curve has a point in its closure other than its generic point. -/
theorem exists_mem_closure_ne (C : ProperCurve sX) :
    ∃ y ∈ closure ({C.point} : Set X), y ≠ C.point := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (by
    have ha : C.ι a ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨a, rfl⟩
    have hb : C.ι b ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨b, rfl⟩
    rw [hcon _ ha, hcon _ hb])⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dim_eq] at h0
  exact absurd h0 (by decide)

/-- No proper curve is contracted by an isomorphism. -/
theorem not_isContractedBy_of_isIso {Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g]
    (C : ProperCurve sX) : ¬ C.IsContractedBy g := by
  intro h
  obtain ⟨y, hy, hne⟩ := C.exists_mem_closure_ne
  exact hne (g.isOpenEmbedding.injective (h y hy))

end MMP.Mori.ProperCurve

namespace AlgebraicGeometry.Scheme.RationalMap

/-- **A rational map over `Z` is defined where both structure morphisms are isomorphisms.** Let
`φ : X ⤏ Y` be a rational map over `Z`, with `f : X ⟶ Z` and `f_Y : Y ⟶ Z` isomorphisms over an
open `U ⊆ Z` and `f⁻¹(U)` nonempty. Then `φ` is defined on `f⁻¹(U)`, where it is `f_Y⁻¹ ∘ f`. -/
theorem exists_partialMap_of_isIso_morphismRestrict {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    {f : X ⟶ Z} {fY : Y ⟶ Z} {φ : X.RationalMap Y} (hφ : φ.compHom fY = f.toRationalMap)
    (U : Z.Opens) [IsIso (f ∣_ U)] [IsIso (fY ∣_ U)] (hne : (f ⁻¹ᵁ U : Set X).Nonempty) :
    ∃ (ι : (f ⁻¹ᵁ U).toScheme ≅ (fY ⁻¹ᵁ U).toScheme) (g : X.PartialMap Y),
      g.toRationalMap = φ ∧ ∃ hO : f ⁻¹ᵁ U ≤ g.domain,
        X.homOfLE hO ≫ g.hom = ι.hom ≫ (fY ⁻¹ᵁ U).ι := by
  obtain ⟨g₀, rfl⟩ := Scheme.PartialMap.toRationalMap_surjective φ
  let ι : (f ⁻¹ᵁ U).toScheme ≅ (fY ⁻¹ᵁ U).toScheme := asIso (f ∣_ U) ≪≫ (asIso (fY ∣_ U)).symm
  have hOd : Dense ((f ⁻¹ᵁ U : X.Opens) : Set X) := (f ⁻¹ᵁ U).isOpen.dense hne
  refine ⟨ι, ⟨f ⁻¹ᵁ U, hOd, ι.hom ≫ (fY ⁻¹ᵁ U).ι⟩, ?_, le_rfl, by simp⟩
  rw [← Scheme.RationalMap.compHom_toRationalMap] at hφ
  obtain ⟨W₁, hW₁, hl, _, hW⟩ := Scheme.PartialMap.toRationalMap_eq_iff.1 hφ
  simp only [Scheme.PartialMap.restrict_hom] at hW
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  set W' : X.Opens := W₁ ⊓ f ⁻¹ᵁ U
  have hl : W₁ ≤ g₀.domain := hl
  have hle1 : W' ≤ W₁ := inf_le_left
  have hle2 : W' ≤ f ⁻¹ᵁ U := inf_le_right
  have hle3 : W' ≤ g₀.domain := hle1.trans hl
  refine ⟨W', by simpa [W', TopologicalSpace.Opens.coe_inf] using
    hW₁.inter_of_isOpen_left hOd W₁.isOpen, hle2, hle3, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom]
  have hA : X.homOfLE hl ≫ g₀.hom ≫ fY = W₁.ι ≫ f := by
    rw [show X.homOfLE hl ≫ g₀.hom ≫ fY = X.homOfLE (le_top : W₁ ≤ ⊤) ≫ X.topIso.hom ≫ f
      from hW, ← Category.assoc, Scheme.topIso_hom, Scheme.homOfLE_ι]
  have haf : (X.homOfLE hle3 ≫ g₀.hom) ≫ fY = W'.ι ≫ f := by
    rw [show X.homOfLE hle3 = X.homOfLE hle1 ≫ X.homOfLE hl by simp, Category.assoc,
      Category.assoc, hA, ← Category.assoc, Scheme.homOfLE_ι]
  have hrange : Set.range (X.homOfLE hle3 ≫ g₀.hom) ⊆ Set.range (fY ⁻¹ᵁ U).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change fY ((X.homOfLE hle3 ≫ g₀.hom) w) ∈ U
    rw [← Scheme.Hom.comp_apply, haf, Scheme.Hom.comp_apply]
    exact hle2 w.2
  let a' : W'.toScheme ⟶ (fY ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (fY ⁻¹ᵁ U).ι (X.homOfLE hle3 ≫ g₀.hom) hrange
  have ha' : a' ≫ (fY ⁻¹ᵁ U).ι = X.homOfLE hle3 ≫ g₀.hom := IsOpenImmersion.lift_fac _ _ _
  have hιf : ι.hom ≫ (fY ∣_ U) = f ∣_ U := by simp [ι]
  have hab : a' = X.homOfLE hle2 ≫ ι.hom := by
    rw [← cancel_mono (fY ∣_ U), ← cancel_mono U.ι]
    calc (a' ≫ fY ∣_ U) ≫ U.ι
        = a' ≫ (fY ⁻¹ᵁ U).ι ≫ fY := by rw [Category.assoc, morphismRestrict_ι]
      _ = W'.ι ≫ f := by rw [← Category.assoc, ha', haf]
      _ = ((X.homOfLE hle2 ≫ ι.hom) ≫ fY ∣_ U) ≫ U.ι := by
          simp only [Category.assoc, reassoc_of% hιf]
          rw [morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  change X.homOfLE hle2 ≫ ι.hom ≫ (fY ⁻¹ᵁ U).ι = X.homOfLE hle3 ≫ g₀.hom
  rw [← Category.assoc, ← hab, ha']

end AlgebraicGeometry.Scheme.RationalMap

@[deprecated MMP.Flips.IsRCartierPullback.isCartierCombination_pullback (since := "2026-11-28")]
alias Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback :=
  MMP.Flips.IsRCartierPullback.isCartierCombination_pullback

@[deprecated MMP.Flips.IsRCartierPullback.isCartierCombination (since := "2026-11-28")]
alias Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback_target :=
  MMP.Flips.IsRCartierPullback.isCartierCombination
