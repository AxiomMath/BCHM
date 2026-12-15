module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.CoordinateSubschemeLiftAux

/-!
Helpers of card `lem_tzn1_base_change_derivations_chart_equality`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_derivations_chart_equality` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_derivations_chart_equality

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Algebra






lemma gen_exists {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  obtain ⟨⟨a, s⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj x
  refine ⟨a, s, ?_⟩
  rw [eq_sub_iff_add_eq]
  exact h

lemma ghext {M N : Type*} [AddCommMonoid M] [AddCommGroup N]
    {f g : GrothendieckAddGroup M →+ N}
    (h : ∀ m, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g := by
  apply GrothendieckAddGroup.lift.symm.injective
  rw [GrothendieckAddGroup.lift_symm_apply, GrothendieckAddGroup.lift_symm_apply]
  ext m
  exact h m

lemma lift_of_of {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) (a : M) :
    GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp f) (GrothendieckAddGroup.of a)
      = GrothendieckAddGroup.of (f a) :=
  congr($(GrothendieckAddGroup.lift.symm_apply_apply (GrothendieckAddGroup.of.comp f)) a)

/-- The group `Qᵍᵖ / θᵍᵖ(Pᵍᵖ)`. -/
abbrev Gq {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q) : Type _ :=
  GrothendieckAddGroup Q ⧸
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range

theorem mk_of_map_eq_zero {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (p : P) : (QuotientAddGroup.mk (GrothendieckAddGroup.of (θ p)) : Gq θ) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨GrothendieckAddGroup.of p, lift_of_of θ p⟩

/-- **Linear forms on the monoid of a base change chart.** Let `θ : P → Q`, `θ'' : R → Q''`,
`ϑ : P → R` and `ι : Q → Q''` be homomorphisms of commutative monoids with `ι ∘ θ = θ'' ∘ ϑ` and
`Q''` cancellative. Assume that some multiple of every element of `Q''` lies in `θ''(R) + ι(Q)`, and
that `θ'' b + ι q = θ'' b' + ι q'` implies the relation of a saturated pushout up to multiples.
Then `ℓ'' ↦ ℓ'' ∘ ιᵍᵖ` is a linear isomorphism `Hom(Q''ᵍᵖ / θ''ᵍᵖ(Rᵍᵖ), k) ≃ Hom(Qᵍᵖ / θᵍᵖ(Pᵍᵖ), k)`
for a field `k` of characteristic zero. -/
theorem exists_linearEquiv_forms {P Q R Q'' : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid R] [AddCommMonoid Q''] [IsCancelAdd Q'']
    (θ : P →+ Q) (θ'' : R →+ Q'') (ϑ : P →+ R) (ι : Q →+ Q'')
    (hcomm : ι.comp θ = θ''.comp ϑ)
    (h3 : ∀ x : Q'', ∃ n : ℕ, n ≠ 0 ∧ ∃ (b : R) (q : Q), n • x = θ'' b + ι q)
    (h5 : ∀ (b b' : R) (q q' : Q), θ'' b + ι q = θ'' b' + ι q' → ∃ n : ℕ, n ≠ 0 ∧
      ∃ a a' : P, n • b + ϑ a = n • b' + ϑ a' ∧ n • q + θ a' = n • q' + θ a)
    {k : Type*} [Field k] [CharZero k] :
    ∃ e : (Gq θ'' →+ k) ≃ₗ[k] (Gq θ →+ k),
      ∀ (ℓ'' : Gq θ'' →+ k) (q : Q),
        e ℓ'' (QuotientAddGroup.mk (GrothendieckAddGroup.of q)) =
          ℓ'' (QuotientAddGroup.mk (GrothendieckAddGroup.of (ι q))) := by
  classical
  let F : GrothendieckAddGroup Q →+ GrothendieckAddGroup Q'' :=
    GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q'')).comp ι)
  have hF : ∀ q, F (GrothendieckAddGroup.of q) = GrothendieckAddGroup.of (ι q) :=
    fun q => lift_of_of ι q
  have hmap : (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)).range ≤
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q'')).comp θ'')).range.comap F := by
    rintro _ ⟨y, rfl⟩
    refine ⟨GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := R)).comp ϑ) y, ?_⟩
    have : (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q'')).comp θ'')).comp
        (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := R)).comp ϑ)) =
        F.comp (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) := by
      refine ghext fun p => ?_
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, lift_of_of, hF]
      rw [← AddMonoidHom.comp_apply ι θ, ← AddMonoidHom.comp_apply θ'' ϑ, hcomm]
    exact DFunLike.congr_fun this y
  let bar : Gq θ →+ Gq θ'' := QuotientAddGroup.map _ _ F hmap
  have hbar : ∀ q, bar (QuotientAddGroup.mk (GrothendieckAddGroup.of q)) =
      QuotientAddGroup.mk (GrothendieckAddGroup.of (ι q)) := fun q => by
    simp only [bar, QuotientAddGroup.map_mk, hF]
  -- the cokernel of `ιᵍᵖ` is torsion
  have hA₀ : ∀ a : Q'', ∃ n : ℕ, n ≠ 0 ∧ ∃ g : Gq θ,
      bar g = n • (QuotientAddGroup.mk (GrothendieckAddGroup.of a) : Gq θ'') := by
    intro a
    obtain ⟨n, hn, b, q, h⟩ := h3 a
    refine ⟨n, hn, QuotientAddGroup.mk (GrothendieckAddGroup.of q), ?_⟩
    rw [hbar, ← QuotientAddGroup.mk_nsmul, ← map_nsmul, h, map_add, QuotientAddGroup.mk_add,
      mk_of_map_eq_zero, zero_add]
  have hA : ∀ x : Gq θ'', ∃ n : ℕ, n ≠ 0 ∧ ∃ g : Gq θ, bar g = n • x := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨a, b, rfl⟩ := gen_exists y
    obtain ⟨n₁, hn₁, g₁, h₁⟩ := hA₀ a
    obtain ⟨n₂, hn₂, g₂, h₂⟩ := hA₀ b
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, n₂ • g₁ - n₁ • g₂, ?_⟩
    rw [map_sub, map_nsmul, map_nsmul, h₁, h₂, QuotientAddGroup.mk_sub, smul_sub]
    simp only [smul_smul]
    rw [mul_comm n₂ n₁]
  -- the kernel of `ιᵍᵖ` is torsion
  have hB : ∀ g : Gq θ, bar g = 0 → ∃ n : ℕ, n ≠ 0 ∧ n • g = 0 := by
    intro g hg
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨q, q', rfl⟩ := gen_exists x
    have h1 : (QuotientAddGroup.mk
        (GrothendieckAddGroup.of (ι q) - GrothendieckAddGroup.of (ι q')) : Gq θ'') = 0 := by
      have := hg
      simp only [bar, QuotientAddGroup.map_mk, map_sub, hF] at this
      exact this
    rw [QuotientAddGroup.eq_zero_iff] at h1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨b, b', rfl⟩ := gen_exists y
    rw [map_sub, lift_of_of, lift_of_of] at hy
    have h2 : GrothendieckAddGroup.of (ι q + θ'' b') =
        GrothendieckAddGroup.of (ι q' + θ'' b) := by
      have hy' := sub_eq_sub_iff_add_eq_add.1 hy
      rw [map_add, map_add, add_comm (GrothendieckAddGroup.of (ι q'))
        (GrothendieckAddGroup.of (θ'' b)), hy']
    have h2' := GrothendieckAddGroup.of_injective h2
    obtain ⟨n, hn, a, a', -, h6⟩ :=
      h5 b' b q q' (by rw [add_comm (θ'' b'), add_comm (θ'' b)]; exact h2')
    refine ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨GrothendieckAddGroup.of a - GrothendieckAddGroup.of a', ?_⟩
    rw [map_sub, lift_of_of, lift_of_of, nsmul_sub, ← map_nsmul, ← map_nsmul]
    have h7 : GrothendieckAddGroup.of (n • q + θ a') = GrothendieckAddGroup.of (n • q' + θ a) :=
      congrArg _ h6
    rw [map_add, map_add] at h7
    rw [sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans h7.symm
  -- the restriction map
  let res : (Gq θ'' →+ k) →ₗ[k] (Gq θ →+ k) :=
    { toFun := fun ℓ'' => ℓ''.comp bar
      map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl
      map_smul' := fun _ _ => AddMonoidHom.ext fun _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ℓ'' h
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨n, hn, g, hg⟩ := hA x
    have h1 : ℓ'' (bar g) = 0 := DFunLike.congr_fun h g
    rw [hg, map_nsmul, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn)
  have hres_surj : Function.Surjective res := by
    intro ℓ
    have hker : ∀ g ∈ bar.ker, ℓ g = 0 := by
      intro g hg
      obtain ⟨n, hn, h0⟩ := hB g hg
      have h1 : ℓ (n • g) = 0 := by rw [h0, map_zero]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn)
    let ℓt : Gq θ ⧸ bar.ker →+ k := QuotientAddGroup.lift bar.ker ℓ hker
    haveI : Module.Baer ℤ k := Module.Baer.of_divisible k
    obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom this
      (QuotientAddGroup.kerLift bar) (QuotientAddGroup.kerLift_injective bar) ℓt
    refine ⟨h, AddMonoidHom.ext fun g => ?_⟩
    have h2 : h (bar g) = ℓt (QuotientAddGroup.mk g) := by
      have := DFunLike.congr_fun hh (QuotientAddGroup.mk g)
      rwa [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk] at this
    exact h2.trans (QuotientAddGroup.lift_mk _ _ _)
  refine ⟨LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩, fun ℓ'' q => ?_⟩
  show ℓ'' (bar _) = _
  rw [hbar]


end Helpers_lem_tzn1_base_change_derivations_chart_equality
