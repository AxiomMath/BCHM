module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalConfigurationConvex
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalMemberAvoidingPoints

/-!
# A real linear system has a member avoiding finitely many points

Let `π : X ⟶ U` be a projective morphism of normal varieties over an infinite field `k`, with `U`
quasi-projective, and let `M` be an `ℝ`-divisor on `X`. Write `|M/U|_ℝ` for its real linear system
`RDivisor.realLinearSystemOver π M` over `U`. Given points `ζ₁, …, ζᵣ` of `X`, with `r ≥ 1`, and
members `G₁, …, Gᵣ ∈ |M/U|_ℝ` such that `ζⱼ` is not in the support of `Gⱼ`, there is a single
member `D ∈ |M/U|_ℝ` whose support contains none of `ζ₁, …, ζᵣ`.

Each difference `Gⱼ - M` is an `ℝ`-linear combination of principal divisors and of Cartier divisors
whose sheaves are pulled back from invertible sheaves on `U`. By
`RDivisor.exists_rational_configuration_convex_combination`, the family `(M, G₁, …, Gᵣ)` is a
convex combination, with positive weights `w₁, …, w_K`, of families `(Cᵢ₀, Cᵢ₁, …, Cᵢᵣ)` of
`ℚ`-divisors such that each `Cᵢⱼ - Cᵢ₀` is a `ℚ`-linear combination of the principal divisors and
pulled-back divisors occurring in the `Gⱼ - M`, and such that `Cᵢⱼ` has the same sign as `Gⱼ` at
every prime divisor for `j ≥ 1`. In particular `Cᵢ₁, …, Cᵢᵣ` are effective `ℚ`-divisors,
`ℚ`-linearly equivalent over `U` to `Cᵢ₀`, and the support of `Cᵢⱼ` does not contain `ζⱼ`. By
`QDivisor.exists_nonneg_qLinearlyEquivalentOver_forall_notMem_supp`, there is an effective
`ℚ`-divisor `Dᵢ`, `ℚ`-linearly equivalent over `U` to `Cᵢ₀`, whose support contains none of the
`ζⱼ`. Then `D = ∑ᵢ wᵢ Dᵢ` is effective, `ℝ`-linearly equivalent over `U` to `∑ᵢ wᵢ Cᵢ₀ = M`, and
its support contains none of the `ζⱼ`.

## Main results

* `RDivisor.exists_mem_realLinearSystemOver_forall_notMem_supp`: if each `ζⱼ` lies outside the
  support of some `Gⱼ ∈ |M/U|_ℝ`, then some `D ∈ |M/U|_ℝ` has support missing every `ζⱼ`.

## Implementation notes

[BCHM] works over `ℂ`; `RDivisor.exists_mem_realLinearSystemOver_forall_notMem_supp` is stated over
any infinite field `k`, as is `QDivisor.exists_nonneg_qLinearlyEquivalentOver_forall_notMem_supp`,
which uses that a vector space over an infinite field is not a finite union of proper subspaces.
The points `ζⱼ` are indexed by an arbitrary nonempty finite type `ι`. `X` is a locally Noetherian,
quasi-compact, irreducible, normal scheme, and `U` carries a structure morphism `sU : U ⟶ Spec k`,
so that `X` is a variety over `k` through `π ≫ sU`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

section Helpers

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The `ℝ`-subspace of divisors that are `ℝ`-linearly equivalent to `0` over `U`. -/
private def relSub (π : X ⟶ U) : Submodule ℝ (RDivisor X) where
  carrier := {E | ∃ (k l : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ)
    (s : Fin l → ℝ) (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j)}
  zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  add_mem' := by
    rintro E E' ⟨k₁, l₁, r₁, φ₁, s₁, L₁, h₁, e₁⟩ ⟨k₂, l₂, r₂, φ₂, s₂, L₂, h₂, e₂⟩
    refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, Fin.append s₁ s₂,
      Fin.append L₁ L₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simpa only [Fin.append_left] using h₁ a
      · simpa only [Fin.append_right] using h₂ b
    · rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, e⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    rw [e, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_eq_mul, mul_smul]

private theorem relSub_iff {π : X ⟶ U} {D D' : RDivisor X} :
    D - D' ∈ relSub π ↔ RLinearlyEquivalentOver π D D' := Iff.rfl

private theorem toR_qsmul (q : ℚ) (D : QDivisor X) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  refine Finsupp.ext fun P => ?_
  change (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
  simp

private theorem toR_lincomb {a b : ℕ} (x : Fin a → ℚ) (y : Fin b → ℚ)
    (φ : Fin a → (RationalFunctions X)ˣ) (L : Fin b → Divisor X) :
    QDivisor.toRDivisor (∑ i, x i • Divisor.toQDivisor (principalDivisor (φ i)) +
        ∑ l, y l • Divisor.toQDivisor (L l)) =
      ∑ i, (x i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) +
        ∑ l, (y l : ℝ) • Divisor.toRDivisor (L l) := by
  simp only [map_add, map_sum, toR_qsmul, QDivisor.toRDivisor_toQDivisor]

private theorem toR_nonneg {D : QDivisor X} (h : 0 ≤ D) : 0 ≤ QDivisor.toRDivisor D := by
  refine Finsupp.le_def.mpr fun P => ?_
  have := Finsupp.le_def.mp h P
  change (0 : ℝ) ≤ ((D P : ℚ) : ℝ)
  exact_mod_cast this

private theorem exists_of_fin
    {k : Type u} [Field k] [Infinite k] [IrreducibleSpace X]
    {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU) [IsNormal U]
    (π : X ⟶ U) (M : RDivisor X)
    {r : ℕ} [NeZero r] (ζ : Fin r → X) (G : Fin r → RDivisor X)
    (hG : ∀ j, G j ∈ realLinearSystemOver π M) (hζ : ∀ j, ζ j ∉ (G j).supp) :
    ∃ D ∈ realLinearSystemOver π M, ∀ j, ζ j ∉ D.supp := by
  classical
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hU' : AlgebraicGeometry.IsQuasiProjectiveVariety k sU := hU
  haveI : LocallyOfFiniteType sU := inferInstance
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  choose kk ll rr φφ ss LL hLL hrel using fun j => (hG j).2
  let A := Σ j : Fin r, Fin (kk j)
  let B := Σ j : Fin r, Fin (ll j)
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let φ : Fin (Fintype.card A) → (RationalFunctions X)ˣ :=
    fun m => φφ (eA.symm m).1 (eA.symm m).2
  let L : Fin (Fintype.card B) → Divisor X := fun m => LL (eB.symm m).1 (eB.symm m).2
  let rco : Fin (Fintype.card A) → Fin r → ℝ :=
    fun m j => if (eA.symm m).1 = j then rr _ (eA.symm m).2 else 0
  let sco : Fin (Fintype.card B) → Fin r → ℝ :=
    fun m j => if (eB.symm m).1 = j then ss _ (eB.symm m).2 else 0
  let Gc : Fin (r + 1) → RDivisor X := Fin.cons (α := fun _ => RDivisor X) M G
  have hcart : ∀ m, (L m).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L m).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩) :=
    fun m => hLL _ _
  have hGc : ∀ j : Fin r, Gc j.succ - Gc 0 =
      ∑ m, rco m j • Divisor.toRDivisor (principalDivisor (φ m)) +
        ∑ m, sco m j • Divisor.toRDivisor (L m) := by
    intro j
    have e1 : ∑ m, rco m j • Divisor.toRDivisor (principalDivisor (φ m)) =
        ∑ i, rr j i • Divisor.toRDivisor (principalDivisor (φφ j i)) := by
      refine (Equiv.sum_comp eA.symm (fun a : A => (if a.1 = j then rr a.1 a.2 else 0) •
        Divisor.toRDivisor (principalDivisor (φφ a.1 a.2)))).trans ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · simp
    have e2 : ∑ m, sco m j • Divisor.toRDivisor (L m) =
        ∑ i, ss j i • Divisor.toRDivisor (LL j i) := by
      refine (Equiv.sum_comp eB.symm (fun a : B => (if a.1 = j then ss a.1 a.2 else 0) •
        Divisor.toRDivisor (LL a.1 a.2))).trans ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · simp
    rw [e1, e2]
    simpa [Gc] using hrel j
  obtain ⟨K, w, C, x, y, hw, hsum, hsign, hrel', hconv⟩ :=
    exists_rational_configuration_convex_combination φ L Gc rco sco hGc
  have hbase : ∀ (κ : Fin K) (j : Fin r),
      QDivisor.toRDivisor (C κ j.succ) - QDivisor.toRDivisor (C κ 0) =
        ∑ m, (x κ m j : ℝ) • Divisor.toRDivisor (principalDivisor (φ m)) +
          ∑ l, (y κ l j : ℝ) • Divisor.toRDivisor (L l) := by
    intro κ j
    have := congrArg QDivisor.toRDivisor (hrel' κ j)
    rw [map_sub, toR_lincomb] at this
    exact this
  have hex : ∀ κ : Fin K, ∃ D' : QDivisor X, 0 ≤ D' ∧
      RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor D')
        (QDivisor.toRDivisor (C κ (0 : Fin r).succ)) ∧ ∀ j, ζ j ∉ D'.supp := by
    intro κ
    refine QDivisor.exists_nonneg_qLinearlyEquivalentOver_forall_notMem_supp hU π ζ
      (fun j => C κ j.succ) ?_ ?_ ?_
    · intro j P
      have h0 : SignType.sign ((C κ j.succ).coeff P) = SignType.sign ((G j).coeff P) := by
        simpa [Gc] using hsign κ j.succ P
      have hGn : 0 ≤ G j P := Finsupp.le_def.mp (hG j).1 P
      have := sign_nonneg_iff.mpr (show 0 ≤ (G j).coeff P from hGn)
      rw [← h0] at this
      exact sign_nonneg_iff.mp this
    · intro j
      refine ⟨_, _, fun m => x κ m j - x κ m 0, φ, fun l => y κ l j - y κ l 0, L, hcart, ?_⟩
      rw [← sub_sub_sub_cancel_right _ _ (QDivisor.toRDivisor (C κ 0)), hbase κ j, hbase κ 0]
      simp only [Rat.cast_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    · intro j hmem
      obtain ⟨E, hE, hE'⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
      apply hζ j
      refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, ?_, hE'⟩
      intro h0
      apply hE
      have h1 : SignType.sign ((C κ j.succ).coeff E) = SignType.sign ((G j).coeff E) := by
        simpa [Gc] using hsign κ j.succ E
      rw [h0, sign_zero] at h1
      exact sign_eq_zero_iff.mp h1
  choose Dk hDk0 hDkeq hDkζ using hex
  refine ⟨∑ κ, w κ • QDivisor.toRDivisor (Dk κ), ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun κ _ => smul_nonneg (hw κ).le (toR_nonneg (hDk0 κ))
  · refine relSub_iff.mp ?_
    have h0 : ∑ κ, w κ • QDivisor.toRDivisor (C κ 0) = M := by
      simpa [Gc] using hconv 0
    have hDM : ∑ κ, w κ • QDivisor.toRDivisor (Dk κ) - M =
        ∑ κ, w κ • (QDivisor.toRDivisor (Dk κ) - QDivisor.toRDivisor (C κ 0)) := by
      rw [← h0]
      simp [smul_sub, Finset.sum_sub_distrib]
    rw [hDM]
    refine Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ ?_
    have a1 : QDivisor.toRDivisor (Dk κ) - QDivisor.toRDivisor (C κ (0 : Fin r).succ) ∈
        relSub π := by
      refine relSub_iff.mpr ?_
      obtain ⟨k₁, l₁, r₁, φ₁, s₁, L₁, h₁, e₁⟩ := hDkeq κ
      exact ⟨k₁, l₁, fun i => (r₁ i : ℝ), φ₁, fun j => (s₁ j : ℝ), L₁, h₁, e₁⟩
    have a2 : QDivisor.toRDivisor (C κ (0 : Fin r).succ) - QDivisor.toRDivisor (C κ 0) ∈
        relSub π :=
      ⟨_, _, fun m => (x κ m 0 : ℝ), φ, fun l => (y κ l 0 : ℝ), L, hcart, hbase κ 0⟩
    have := add_mem a1 a2
    rwa [sub_add_sub_cancel] at this
  · intro j hj
    obtain ⟨E, hE, hE'⟩ := DivisorWithCoeffs.mem_supp_iff.mp hj
    apply hE
    have hz : ∀ κ, Dk κ E = 0 := fun κ => by
      by_contra hne
      exact hDkζ κ j (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hne, hE'⟩)
    have hR : ∀ (D : QDivisor X) (E : PrimeDivisor X),
        QDivisor.toRDivisor D E = (D E : ℝ) := fun _ _ => rfl
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, hR, hz]

end Helpers

/-- Let `π : X ⟶ U` be a projective morphism of normal varieties over an infinite field `k` with
`U` quasi-projective, and `M` an `ℝ`-divisor on `X`. If `ζ : ι → X` is a nonempty finite family of
points and `G : ι → RDivisor X` is a family of members of `realLinearSystemOver π M` with
`ζ j ∉ (G j).supp` for every `j`, then some `D ∈ realLinearSystemOver π M` has `ζ j ∉ D.supp` for
every `j`. -/
@[mmp "lem_bpr_real_members_avoiding_points"]
public theorem exists_mem_realLinearSystemOver_forall_notMem_supp
    {k : Type u} [Field k] [Infinite k]
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU) [IsNormal U]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (M : RDivisor X)
    {ι : Type*} [Finite ι] [Nonempty ι] (ζ : ι → X) (G : ι → RDivisor X)
    (hG : ∀ j, G j ∈ realLinearSystemOver π M) (hζ : ∀ j, ζ j ∉ (G j).supp) :
    ∃ D ∈ realLinearSystemOver π M, ∀ j, ζ j ∉ D.supp := by
  haveI : NeZero (Nat.card ι) := ⟨Nat.card_pos.ne'⟩
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  obtain ⟨D, hD, hDζ⟩ := exists_of_fin hU π M (fun j => ζ (e.symm j)) (fun j => G (e.symm j))
    (fun j => hG _) (fun j => hζ _)
  exact ⟨D, hD, fun j => by simpa using hDζ (e j)⟩

end RDivisor

end MMP.Mori
