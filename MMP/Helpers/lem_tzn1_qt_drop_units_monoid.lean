module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_monoid`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_monoid` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_monoid

open TensorProduct



lemma lift_of_apply {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

lemma exists_of_sub {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

lemma lift_injective {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub x
  rw [map_sub, lift_of_apply, lift_of_apply, sub_eq_zero] at hx
  rw [hf hx, sub_self]



/-- The map `Pᵍᵖ → Pᵍᵖ ⊗ ℚ`. -/
def jhom (P : Type*) [AddCommMonoid P] :
    Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom

lemma jhom_apply {P : Type*} [AddCommMonoid P] (g : Algebra.GrothendieckAddGroup P) :
    jhom P g = (1 : ℚ) ⊗ₜ[ℤ] g := rfl


/-- The map `P → Pᵍᵖ ⊗ ℚ`. -/
def iota (P : Type*) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (jhom P).comp Algebra.GrothendieckAddGroup.of

lemma iota_apply {P : Type*} [AddCommMonoid P] (p : P) :
    iota P p = (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of p := rfl


lemma exists_nsmul_mem_closure_of_mem_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {κ : Type*} (f : κ → V) {x : V} (hx : x ∈ Submodule.span ℚ (Set.range f)) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubgroup.closure (Set.range f) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using AddSubgroup.subset_closure hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add]
    have h1 : (n * m) • x = m • (n • x) := by rw [mul_comm, mul_smul]
    have h2 : (n * m) • y = n • (m • y) := by rw [mul_smul]
    rw [h1, h2]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hx m) (AddSubgroup.nsmul_mem _ hy n)
  | smul c x _ hx =>
    obtain ⟨n, hn, hx⟩ := hx
    refine ⟨n * c.den, Nat.mul_pos hn c.den_pos, ?_⟩
    have h1 : ((n * c.den : ℕ) : ℚ) * c = (c.num : ℚ) * n := by
      push_cast
      linear_combination (n : ℚ) * Rat.mul_den_eq_num c
    have h2 : (n * c.den) • (c • x) = c.num • (n • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, h1, ← Nat.cast_smul_eq_nsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    rw [h2]
    exact AddSubgroup.zsmul_mem _ hx _

lemma nsmul_eq_zero_of_rat {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ} (hn : n ≠ 0)
    {x : V} (h : n • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)

/-- The map `w ↦ ∑ w_k θ(e_k)` from `ℤ^(ι)` to `Pᵍᵖ`. -/
noncomputable def rho {P : Type*} [AddCommMonoid P] {ι : Type*} (θ : (ι →₀ ℕ) →+ P) :
    (ι →₀ ℤ) →+ Algebra.GrothendieckAddGroup P :=
  Finsupp.liftAddHom fun k =>
    zmultiplesHom _ (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single k 1)))

lemma rho_single {P : Type*} [AddCommMonoid P] {ι : Type*} (θ : (ι →₀ ℕ) →+ P) (k : ι)
    (m : ℤ) : rho θ (Finsupp.single k m) =
      m • Algebra.GrothendieckAddGroup.of (θ (Finsupp.single k 1)) := by
  simp [rho]

lemma rho_injective {P : Type*} [AddCommMonoid P] {ι : Type*} (θ : (ι →₀ ℕ) →+ P)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ))) : Function.Injective (rho θ) := by
  let κ : (ι →₀ ℤ) →+ Algebra.GrothendieckAddGroup (ι →₀ ℕ) :=
    Finsupp.liftAddHom fun k =>
      zmultiplesHom _ (Algebra.GrothendieckAddGroup.of (Finsupp.single k 1))
  let μ : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have h1 : (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)).comp κ = rho θ :=
    Finsupp.addHom_ext fun k m => by
      rw [AddMonoidHom.comp_apply, rho_single]
      simp only [κ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul,
        lift_of_apply, AddMonoidHom.comp_apply]
  have h2 : μ.comp κ = AddMonoidHom.id _ :=
    Finsupp.addHom_ext fun k m => by
      rw [AddMonoidHom.comp_apply]
      simp only [κ, μ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, map_zsmul,
        lift_of_apply, AddMonoidHom.id_apply]
      simp [Finsupp.mapRange_single]
  intro a b hab
  have h3 : κ a = κ b := hθ (by
    have := congrArg (fun f => f a) h1
    have h4 := congrArg (fun f => f b) h1
    simp only [AddMonoidHom.comp_apply] at this h4
    rw [this, h4]; exact hab)
  have := congrArg μ h3
  have e1 := congrArg (fun f => f a) h2
  have e2 := congrArg (fun f => f b) h2
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at e1 e2
  rw [e1, e2] at this
  exact this

lemma exists_finsupp_of_mem_closure {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P) (p : ι → Prop) {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun k : {k // p k} =>
      iota P (θ (Finsupp.single k.1 1)))) :
    ∃ w : ι →₀ ℤ, (∀ k, w k ≠ 0 → p k) ∧ x = jhom P (rho θ w) := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨Finsupp.single k.1 1, fun k' hk' => ?_, ?_⟩
    · by_cases h : k' = k.1
      · exact h ▸ k.2
      · rw [Finsupp.single_apply, if_neg (Ne.symm h)] at hk'
        exact absurd rfl hk'
    · rw [rho_single, one_smul]; rfl
  | zero => exact ⟨0, fun k hk => absurd rfl hk, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨w', hw', rfl⟩ := hy
    refine ⟨w + w', fun k hk => ?_, by simp⟩
    by_cases h : w k = 0
    · rw [Finsupp.add_apply, h, zero_add] at hk; exact hw' k hk
    · exact hw k h
  | neg x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨-w, fun k hk => hw k (by simpa using hk), by simp⟩


lemma exists_iota_eq_of_mem_closure {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P) {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun k : {k : ι // IsAddUnit (θ (Finsupp.single k 1))} =>
      iota P (θ (Finsupp.single k.1 1)))) : ∃ c : P, IsAddUnit c ∧ iota P c = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨_, k.2, rfl⟩
  | zero => exact ⟨0, isAddUnit_zero, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact ⟨c + c', hc.add hc', map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨c, ⟨u, rfl⟩, rfl⟩ := hx
    refine ⟨((-u : AddUnits P) : P), (-u).isAddUnit, ?_⟩
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, AddUnits.neg_add, map_zero]


lemma exists_nsmul_mem_of_isAddFG {P : Type*} [AddCommMonoid P] [IsAddFG P]
    {V : Type*} [AddCommGroup V] (K : AddSubgroup V) (φ : P →+ V)
    (hφ : ∀ p, ∃ n : ℕ, 0 < n ∧ n • φ p ∈ K) :
    ∃ N : ℕ, 0 < N ∧ ∀ p, N • φ p ∈ K := by
  classical
  obtain ⟨s, hs⟩ := IsAddFG.out (M := P)
  have key : ∀ s : Finset P, ∃ N : ℕ, 0 < N ∧ ∀ p ∈ s, N • φ p ∈ K := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨N, hN, h⟩ := ih
      obtain ⟨n, hn, hn'⟩ := hφ a
      refine ⟨N * n, Nat.mul_pos hN hn, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [mul_smul]; exact K.nsmul_mem hn' N
      · rw [mul_comm, mul_smul]; exact K.nsmul_mem (h p hp) n
  obtain ⟨N, hN, h⟩ := key s
  refine ⟨N, hN, fun p => ?_⟩
  have hp : p ∈ AddSubsemigroup.closure (s : Set P) := by rw [hs]; trivial
  induction hp using AddSubsemigroup.closure_induction with
  | mem x hx => exact h x hx
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact K.add_mem hx hy


end Helpers_lem_tzn1_qt_drop_units_monoid
