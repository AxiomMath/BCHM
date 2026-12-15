module

public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Affine families of `ℝ`-Cartier pull-backs and rational points of open conditions

Let `f : Y ⟶ X` be a morphism of normal schemes. The pull-back of `ℝ`-Cartier divisors, the
relation `MMP.Flips.IsRCartierPullback f D G` ("`G` is a pull-back of `D` along `f`"), is linear:
if `G₀` and `gᵢ` are pull-backs of `D₀` and `dᵢ`, then `G₀ + ∑ᵢ xᵢ gᵢ` is a pull-back of
`D₀ + ∑ᵢ xᵢ dᵢ` for every `x ∈ ℝ^ι`. So the pull-back of a family of divisors depending affinely
on a real parameter `x` depends affinely on `x`, and its coefficients are continuous in `x`.

A property of `x` holding on a neighbourhood of a real point `b` then holds at a rational point,
since `ℚ^ι` is dense in `ℝ^ι`; this is how a real boundary is replaced by a nearby rational one.
The divisors in question are written `∑ᵢ cᵢ Pᵢ` on a family of distinct prime divisors `Pᵢ`, whose
coefficients are `cᵢ` along `Pᵢ` and `0` elsewhere.

## Main results

* `MMP.Flips.IsRCartierPullback.add_smul`, `MMP.Flips.IsRCartierPullback.add_sum_smul`: the
  pull-back of `D₀ + ∑ᵢ xᵢ dᵢ` is `G₀ + ∑ᵢ xᵢ gᵢ`.
* `DenseRange.exists_of_eventually_nhds`: a property holding near a point holds at a point of
  any dense range, for instance at a point of `ℚ^ι` inside `ℝ^ι`.
* `Finsupp.univ_sum_single_apply_of_injective`, `Finsupp.univ_sum_single_apply_of_forall_ne`:
  the coefficient of `∑ᵢ cᵢ Pᵢ` is `cᵢ` at `Pᵢ` when `P` is injective, and `0` away from the `Pᵢ`.
* `MMP.Mori.QDivisor.toRDivisor_single`: the `ℚ`-divisor `c P`, regarded as an `ℝ`-divisor, is
  `(c : ℝ) P`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Topology

/-- A property holding on a neighbourhood of `t` holds at a point of any dense range. -/
theorem DenseRange.exists_of_eventually_nhds {α β : Type*} [TopologicalSpace β] {f : α → β}
    (hf : DenseRange f) {t : β} {Q : β → Prop} (h : ∀ᶠ s in 𝓝 t, Q s) : ∃ a, Q (f a) := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := ((mem_closure_iff_frequently.1 (hf t)).and_eventually h).exists
  exact ⟨a, ha⟩

namespace Finsupp

variable {ι α M : Type*} [Fintype ι] [AddCommMonoid M] {P : ι → α}

/-- For an injective family `P`, the coefficient of `∑ⱼ cⱼ Pⱼ` at `Pᵢ` is `cᵢ`. -/
theorem univ_sum_single_apply_of_injective (hP : Function.Injective P) (c : ι → M) (i : ι) :
    (∑ j, single (P j) (c j)) (P i) = c i := by
  classical
  simp [finset_sum_apply, single_apply, hP.eq_iff]

/-- The coefficient of `∑ⱼ cⱼ Pⱼ` away from the `Pⱼ` is `0`. -/
theorem univ_sum_single_apply_of_forall_ne (c : ι → M) {a : α} (ha : ∀ i, P i ≠ a) :
    (∑ j, single (P j) (c j)) a = 0 := by
  classical
  simp [finset_sum_apply, single_apply, ha]

end Finsupp

namespace MMP.Mori.QDivisor

/-- The `ℚ`-divisor `c P`, regarded as an `ℝ`-divisor, is `(c : ℝ) P`. -/
theorem toRDivisor_single {X : Scheme.{u}} (P : PrimeDivisor X) (c : ℚ) :
    toRDivisor (Finsupp.single P c) = Finsupp.single P (c : ℝ) :=
  Finsupp.mapRange_single (hf := map_zero _)

end MMP.Mori.QDivisor

namespace MMP.Flips

open MMP.Mori

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] {f : Y ⟶ X}

/-- If `G` and `G'` are pull-backs of `D` and `D'`, then `G + a G'` is a pull-back of `D + a D'`. -/
theorem IsRCartierPullback.add_smul {D D' : RDivisor X} {G G' : RDivisor Y}
    (h : IsRCartierPullback f D G) (h' : IsRCartierPullback f D' G') (a : ℝ) :
    IsRCartierPullback f (D + a • D') (G + a • G') := by
  simpa using h.smul_add_smul h' 1 a

/-- **Pull-backs of affine families.** If `G₀` and `gᵢ` are pull-backs of `D₀` and `dᵢ`, then
`G₀ + ∑ᵢ xᵢ gᵢ` is a pull-back of `D₀ + ∑ᵢ xᵢ dᵢ`. -/
theorem IsRCartierPullback.add_sum_smul {ι : Type*} [Fintype ι] {D₀ : RDivisor X}
    {G₀ : RDivisor Y} (h₀ : IsRCartierPullback f D₀ G₀) {d : ι → RDivisor X}
    {g : ι → RDivisor Y} (hd : ∀ i, IsRCartierPullback f (d i) (g i)) (x : ι → ℝ) :
    IsRCartierPullback f (D₀ + ∑ i, x i • d i) (G₀ + ∑ i, x i • g i) := by
  classical
  suffices ∀ s : Finset ι,
      IsRCartierPullback f (D₀ + ∑ i ∈ s, x i • d i) (G₀ + ∑ i ∈ s, x i • g i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    convert ih.add_smul (hd a) (x a) using 1 <;> abel

end MMP.Flips
