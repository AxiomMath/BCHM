module
public import MMP.Formalized.def_tzn1_base_change_chart_saturated_pushout
public import MMP.Formalized.def_tzn1_toric_monoid
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The saturated pushout is a toric monoid

For homomorphisms `θ : P →+ Q` and `ϑ : P →+ R` of commutative monoids with `Q` and `R` finitely
generated, the vertex `(saturatedPushout θ ϑ).pt` of the saturated pushout of `θ` and `ϑ` is a
toric monoid. Write `Mᵍᵖ` for the group completion of a commutative monoid `M` and `fᵍᵖ` for the
induced homomorphism of group completions, and write `Γ` for the quotient of `Rᵍᵖ × Qᵍᵖ` by the
subgroup `{(ϑᵍᵖ v, -θᵍᵖ v)}` and then by its torsion subgroup. The vertex is a submonoid of the
torsion-free group `Γ`, hence cancellative and torsion free, and it is saturated in its group
completion. It is the saturation, in the finitely generated free abelian group `Γ`, of the image
of the finitely generated monoid `R × Q`, and the saturation of a finitely generated submonoid of
such a group is finitely generated.

## Main results

* `isToricAddMonoid_saturatedPushout`: for `θ : P →+ Q` and `ϑ : P →+ R` with `Q` and `R`
  finitely generated, `(saturatedPushout θ ϑ).pt` is a toric monoid.

## Implementation notes

In [AK00] the monoids `P` and `R` are free of finite rank, `Q` is toric and `θᵍᵖ` is injective.
The result holds whenever `Q` and `R` are finitely generated, for an arbitrary commutative monoid
`P`, and is stated in that generality.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

public section

universe u

namespace MMP

private theorem gg_exists {M : Type*} [AddCommMonoid M] (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.ind with
  | _ y =>
    obtain ⟨m, s⟩ := y
    refine ⟨m, s, ?_⟩
    show AddLocalization.mk m s = _
    rw [eq_sub_iff_add_eq]
    have h1 : Algebra.GrothendieckAddGroup.of (s : M) = AddLocalization.mk (s : M) 0 := rfl
    have h2 : Algebra.GrothendieckAddGroup.of m = AddLocalization.mk m 0 := rfl
    rw [h1, h2, AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    refine ⟨0, ?_⟩
    simp [add_comm]

/-- The saturation `{x | ∃ n ≠ 0, n • x ∈ S}` of a finitely generated submonoid `S` of a
torsion-free abelian group, which generates the group, is finitely generated (Gordan's lemma). -/
private theorem fg_sat {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (S S' : AddSubmonoid G) (T : Finset G) (hT : AddSubmonoid.closure (T : Set G) = S)
    (hgen : ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, g = a - b)
    (hS' : ∀ x, x ∈ S' ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S) : AddMonoid.FG S' := by
  classical
  have hSS' : S ≤ S' := fun x hx => (hS' x).2 ⟨1, one_ne_zero, by simpa using hx⟩
  have hTS : ∀ t ∈ T, t ∈ S := fun t ht => hT ▸ AddSubmonoid.subset_closure ht
  have hSG : S ≤ (AddSubgroup.closure (T : Set G)).toAddSubmonoid := by
    rw [← hT]; exact AddSubmonoid.closure_le.2 AddSubgroup.subset_closure
  have hGfg : AddGroup.FG G := by
    rw [AddGroup.fg_iff]
    refine ⟨T, ?_, T.finite_toSet⟩
    rw [_root_.eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ := hgen g
    exact sub_mem (hSG ha) (hSG hb)
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 hGfg
  have htf : Module.IsTorsionFree ℤ G := by
    refine ⟨fun r hr => ?_⟩
    intro a b hab
    have hr0 : r ≠ 0 := hr.left.ne_zero
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg r
    · have hn : n ≠ 0 := by rintro rfl; simp at hr0
      simp only [natCast_zsmul] at hab
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hab
    · have hn : n ≠ 0 := by rintro rfl; simp at hr0
      simp only [neg_smul, natCast_zsmul, neg_inj] at hab
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hab
  have hfree : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  obtain ⟨ι, _, φ, hφ⟩ : ∃ (ι : Type _) (_ : Fintype ι) (φ : G →+ (ι → ℤ)),
      Function.Injective φ :=
    ⟨_, inferInstance, (Module.Free.chooseBasis ℤ G).equivFun.toLinearMap.toAddMonoidHom,
      (Module.Free.chooseBasis ℤ G).equivFun.injective⟩
  let C : ι → ℤ := fun j => ∑ a ∈ T, |φ a j|
  let F : Set S' := {y | ∀ j, |φ y j| ≤ C j}
  have hFfin : F.Finite := by
    have : (Set.univ.pi fun j => Set.Icc (-C j) (C j)).Finite :=
      Set.Finite.pi (fun j => Set.finite_Icc _ _)
    refine (this.preimage (f := fun y : S' => φ y.1) ?_).subset ?_
    · intro x _ y _ h; exact Subtype.ext (hφ h)
    · intro y hy j _; exact abs_le.1 (hy j)
  rw [AddMonoid.fg_iff]
  refine ⟨F, ?_, hFfin⟩
  let N : AddSubmonoid G := (AddSubmonoid.closure F).map S'.subtype
  have hN : ∀ z (hz : z ∈ S'), (∀ j, |φ z j| ≤ C j) → z ∈ N := fun z hz hb =>
    ⟨⟨z, hz⟩, AddSubmonoid.subset_closure hb, rfl⟩
  have hmain : ∀ x ∈ S', x ∈ N := by
    intro x hx
    obtain ⟨n, hn, hnx⟩ := (hS' x).1 hx
    rw [← hT, AddSubmonoid.mem_closure_finset] at hnx
    obtain ⟨f, hfs, hf⟩ := hnx
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 = x - ∑ a ∈ T, (f a / n) • a := ⟨_, rfl⟩
    have h1 : n • x0 = ∑ a ∈ T, (f a % n) • a := by
      rw [hx0, smul_sub, ← hf, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : f a • a = (f a % n) • a + (n * (f a / n)) • a := by
        rw [← add_smul, Nat.mod_add_div]
      rw [smul_smul, e]; abel
    have hx0S : x0 ∈ S' := (hS' x0).2 ⟨n, hn, by
      rw [h1]; exact sum_mem fun a ha => nsmul_mem (hTS a ha) _⟩
    have hb : ∀ j, |φ x0 j| ≤ C j := by
      intro j
      have h2 : (n:ℤ) * φ x0 j = ∑ a ∈ T, ((f a % n : ℕ):ℤ) * φ a j := by
        have := congrArg (fun g => φ g j) h1
        simpa [map_nsmul, map_sum, Finset.sum_apply, nsmul_eq_mul] using this
      have h3 : |(n:ℤ) * φ x0 j| ≤ n * C j := by
        rw [h2]
        calc |∑ a ∈ T, ((f a % n : ℕ):ℤ) * φ a j| ≤ ∑ a ∈ T, |((f a % n : ℕ):ℤ) * φ a j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a ∈ T, (n:ℤ) * |φ a j| := Finset.sum_le_sum fun a _ => by
              rw [abs_mul, Nat.abs_cast]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)).le) (abs_nonneg _)
          _ = n * C j := by rw [Finset.mul_sum]
      rw [abs_mul, Nat.abs_cast] at h3
      exact le_of_mul_le_mul_left h3 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have : x = x0 + ∑ a ∈ T, (f a / n) • a := by rw [hx0]; abel
    rw [this]
    exact add_mem (hN x0 hx0S hb) (sum_mem fun a ha => nsmul_mem (hN a (hSS' (hTS a ha))
      (fun j => Finset.single_le_sum (f := fun a => |φ a j|) (fun _ _ => abs_nonneg _) ha)) _)
  rw [_root_.eq_top_iff]
  intro y _
  obtain ⟨z, hz, hzy⟩ := hmain y.1 y.2
  have : z = y := Subtype.ext hzy
  exact this ▸ hz

private theorem toric_of_sat {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (S S' : AddSubmonoid G) (T : Finset G) (hT : AddSubmonoid.closure (T : Set G) = S)
    (hgen : ∀ g : G, ∃ a ∈ S, ∃ b ∈ S, g = a - b)
    (hS' : ∀ x, x ∈ S' ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S) : IsToricAddMonoid S' := by
  haveI : IsCancelAdd S' := inferInstance
  haveI : HasUniqueDiv S' := ⟨fun n hn a b h => Subtype.ext
    (IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
      (congrArg Subtype.val h))⟩
  haveI : IsAddFG S' := fg_sat S S' T hT hgen hS'
  haveI : IsAffineAddMonoid S' := {}
  refine { mem_range_of_nsmul_mem_range := ?_ }
  intro n x hn ⟨s, hs⟩
  obtain ⟨a, b, rfl⟩ := gg_exists x
  let j : Algebra.GrothendieckAddGroup S' →+ G := Algebra.GrothendieckAddGroup.lift S'.subtype
  have hj : ∀ c : S', j (Algebra.GrothendieckAddGroup.of c) = c := fun c =>
    congr($(Algebra.GrothendieckAddGroup.lift.symm_apply_apply S'.subtype) c)
  have h1 := congrArg j hs
  rw [map_nsmul, map_sub, hj, hj, hj] at h1
  have h2 : n • ((a : G) - b) ∈ S' := by rw [← h1]; exact s.2
  obtain ⟨m, hm, hmx⟩ := (hS' _).1 h2
  have h3 : (a : G) - b ∈ S' := (hS' _).2 ⟨m * n, mul_ne_zero hm hn, by
    rw [mul_smul]; exact hmx⟩
  refine ⟨⟨_, h3⟩, ?_⟩
  have h4 : (⟨_, h3⟩ : S') + b = a := Subtype.ext (sub_add_cancel _ _)
  rw [eq_sub_iff_add_eq, ← map_add, h4]

private theorem toric_of_quotient {R Q : Type*} [AddCommMonoid R] [AddCommMonoid Q]
    [AddMonoid.FG R] [AddMonoid.FG Q] {Γ : Type*} [AddCommGroup Γ] (π : R × Q →+ Γ)
    (hπ : ∀ g : Γ, ∃ a b, g = π a - π b) (S' : AddSubmonoid (Γ ⧸ AddCommGroup.torsion Γ))
    (hS' : ∀ x, x ∈ S' ↔ ∃ n : ℕ, n ≠ 0 ∧
      n • x ∈ AddMonoidHom.mrange ((QuotientAddGroup.mk' (AddCommGroup.torsion Γ)).comp π)) :
    IsToricAddMonoid S' := by
  classical
  haveI : IsAddTorsionFree (Γ ⧸ AddCommGroup.torsion Γ) := QuotientAddGroup.instIsAddTorsionFree Γ
  set π' := (QuotientAddGroup.mk' (AddCommGroup.torsion Γ)).comp π with hπ'
  obtain ⟨U, hU, hUfin⟩ := AddMonoid.fg_iff.1 (inferInstance : AddMonoid.FG (R × Q))
  refine toric_of_sat (AddMonoidHom.mrange π') S' (hUfin.image π').toFinset ?_ ?_ hS'
  · rw [Set.Finite.coe_toFinset, ← AddMonoidHom.map_mclosure, hU, AddMonoidHom.mrange_eq_map]
  · intro g
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨a, b, rfl⟩ := hπ y
    exact ⟨π' a, ⟨a, rfl⟩, π' b, ⟨b, rfl⟩, by simp [hπ']⟩

/-- For homomorphisms `θ : P →+ Q` and `ϑ : P →+ R` of commutative monoids with `Q` and `R`
finitely generated, the vertex `(saturatedPushout θ ϑ).pt` of the saturated pushout is a toric
monoid. -/
@[mmp "lem_tzn1_base_change_chart_saturated_pushout_toric"]
public theorem isToricAddMonoid_saturatedPushout {P Q R : Type u} [AddCommMonoid P]
    [AddCommMonoid Q] [AddCommMonoid R] [AddMonoid.FG Q] [AddMonoid.FG R]
    (θ : P →+ Q) (ϑ : P →+ R) :
    IsToricAddMonoid (saturatedPushout θ ϑ).pt := by
  unfold saturatedPushout
  dsimp only
  refine toric_of_quotient (R := R) (Q := Q)
    ((QuotientAddGroup.mk' _).comp
      (Algebra.GrothendieckAddGroup.of.prodMap Algebra.GrothendieckAddGroup.of)) ?_ _
    (fun x => Iff.rfl)
  intro g
  obtain ⟨⟨y1, y2⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨a, b, rfl⟩ := gg_exists y1
  obtain ⟨c, d, rfl⟩ := gg_exists y2
  exact ⟨(a, c), (b, d), (QuotientAddGroup.mk' _).map_sub
    (Algebra.GrothendieckAddGroup.of.prodMap Algebra.GrothendieckAddGroup.of (a, c))
    (Algebra.GrothendieckAddGroup.of.prodMap Algebra.GrothendieckAddGroup.of (b, d))⟩

end MMP

end
