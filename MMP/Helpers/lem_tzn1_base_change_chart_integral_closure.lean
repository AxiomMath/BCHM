module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_base_change_chart_integral_closure`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_chart_integral_closure` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_chart_integral_closure

universe u

open Algebra (GrothendieckAddGroup)
open scoped AddMonoidAlgebra TensorProduct
open AddMonoidAlgebra




section Aux



variable {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ]

/-- The `k`-algebra map `k[Γ] → ∏_κ k[Γ_f]`, `χ^g ↦ (κ̃(g) χ^ḡ)_κ`. -/
noncomputable def splitMap (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k) :
    k[Γ] →ₐ[k] (AddChar (AddCommGroup.torsion Γ) k → k[Γ ⧸ AddCommGroup.torsion Γ]) :=
  AddMonoidAlgebra.lift k _ Γ
    { toFun := fun g κ => single (QuotientAddGroup.mk (Multiplicative.toAdd g))
        (κ' κ (Multiplicative.toAdd g))
      map_one' := by
        funext κ
        simp [AddMonoidAlgebra.one_def]
      map_mul' := fun g h => by
        funext κ
        simp [single_mul_single, AddChar.map_add_eq_mul] }

theorem splitMap_single (κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k) (g : Γ) :
    splitMap κ' (single g 1) = fun κ ↦ single (QuotientAddGroup.mk g) (κ' κ g) := by
  simp [splitMap, AddMonoidAlgebra.lift_single]

theorem single_mem_supported' {M : Type*} [AddCommMonoid M] {S : Set M} {g : M}
    (hg : g ∈ S) (c : k) : (single g c : k[M]) ∈ supported k k S := by
  rw [mem_supported]
  intro x hx
  have := Finsupp.support_single_subset (Finset.mem_coe.1 hx)
  rw [Finset.mem_singleton] at this
  rw [this]; exact hg

variable (Γ) in
/-- The monoid-theoretic data of the normalization problem. -/
structure Data where
  Q0 : AddSubmonoid Γ
  u : Γ
  Sbar : AddSubmonoid (Γ ⧸ AddCommGroup.torsion Γ)
  hu : u ∈ Q0
  hstar : ∀ g : Γ, (∃ N : ℕ, N ≠ 0 ∧ N • g ∈ Q0) → ∃ m : ℕ, g + m • u ∈ Q0
  hS : ∀ x, x ∈ Sbar ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ q ∈ Q0, n • x = QuotientAddGroup.mk q


variable (D : Data Γ)

theorem mk_mem {g : Γ} (hg : g ∈ D.Q0) :
    (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar :=
  (D.hS _).2 ⟨1, one_ne_zero, g, hg, by simp⟩

theorem exists_nsmul_mem {g : Γ}
    (hg : (QuotientAddGroup.mk g : Γ ⧸ AddCommGroup.torsion Γ) ∈ D.Sbar) :
    ∃ N : ℕ, N ≠ 0 ∧ N • g ∈ D.Q0 := by
  obtain ⟨n, hn, q, hq, h⟩ := (D.hS _).1 hg
  have h1 : n • g - q ∈ AddCommGroup.torsion Γ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, h,
      sub_self]
  obtain ⟨M, hM, hMx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 h1)
  refine ⟨M * n, mul_ne_zero hM.ne' hn, ?_⟩
  have h2 : M • (n • g) = M • q := by rw [← sub_eq_zero, ← smul_sub, hMx]
  rw [mul_smul, h2]
  exact D.Q0.nsmul_mem hq M




variable (k) in
/-- The embedding `k[S] → k[G]` of the monoid algebra of a submonoid. -/
noncomputable abbrev incl {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) :
    k[S] →ₐ[k] k[G] :=
  mapDomainAlgHom k k S.subtype

theorem incl_single {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) (s : S) (c : k) :
    incl k S (single s c) = single (s : G) c := by
  simp [incl, mapDomainAlgHom_apply, mapDomain_single]

theorem incl_injective {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) :
    Function.Injective (incl k S) := by
  intro a b h
  simp only [incl, mapDomainAlgHom_apply] at h
  exact mapDomain_injective S.subtype_injective h

theorem mem_range_incl {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G) (x : k[G]) :
    x ∈ (incl k S).range ↔ x ∈ supported k k (S : Set G) := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    rw [mem_supported]
    intro z hz
    simp only [incl, mapDomainAlgHom_apply, coeff_mapDomain] at hz
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hz))
    exact s.2
  · intro hx
    refine ⟨comapDomain S.subtype S.subtype_injective x, ?_⟩
    simp only [incl, mapDomainAlgHom_apply]
    refine mapDomain_comapDomain ?_ S.subtype_injective
    intro z hz
    rw [mem_supported] at hx
    exact ⟨⟨z, hx hz⟩, rfl⟩

variable (k Γ) in
/-- The configuration of the normalization problem. -/
structure Cfg extends Data Γ where
  κ' : AddChar (AddCommGroup.torsion Γ) k → AddChar Γ k
  hκ' : ∀ κ (t : AddCommGroup.torsion Γ), κ' κ t = κ t
  Abar : Subalgebra k k[Γ]
  hA : ∀ a, a ∈ Abar ↔ a ∈ supported k k (Q0 : Set Γ)


variable [IsAlgClosed k] [CharZero k] [Finite (AddCommGroup.torsion Γ)] (C : Cfg k Γ)









theorem addChar_ne_zero {A : Type*} [AddCommGroup A] (κ : AddChar A k) (a : A) :
    κ a ≠ 0 := by
  intro h0
  have := AddChar.map_add_eq_mul κ a (-a)
  rw [h0, zero_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
  exact one_ne_zero this


section Frac

variable [IsDomain k[C.Sbar]] [IsIntegrallyClosed k[C.Sbar]]





theorem single_ne_zero' {M : Type*} [AddCommMonoid M] {c : k} (hc : c ≠ 0) (a : M) :
    (single a c : k[M]) ≠ 0 := by
  intro h
  apply hc
  simpa [coeff_single] using congrArg (fun f : k[M] => f.coeff a) h



/-- The embedding `∏_κ k[Q''] → ∏_κ Frac k[Q'']`. -/
noncomputable def jmap :
    (AddChar (AddCommGroup.torsion Γ) k → k[C.Sbar]) →ₐ[k]
      (AddChar (AddCommGroup.torsion Γ) k → FractionRing k[C.Sbar]) :=
  Pi.algHom k (fun _ => FractionRing k[C.Sbar])
    (fun κ => (IsScalarTower.toAlgHom k k[C.Sbar] (FractionRing k[C.Sbar])).comp
      (Pi.evalAlgHom k (fun _ => k[C.Sbar]) κ))











end Frac



section Bridge

theorem gg_exists {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  induction x using AddLocalization.ind with
  | _ y =>
    obtain ⟨m, s⟩ := y
    refine ⟨m, s, ?_⟩
    show AddLocalization.mk m s = _
    rw [eq_sub_iff_add_eq]
    have h1 : GrothendieckAddGroup.of (s : M) = AddLocalization.mk (s : M) 0 := rfl
    have h2 : GrothendieckAddGroup.of m = AddLocalization.mk m 0 := rfl
    rw [h1, h2, AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    refine ⟨0, ?_⟩
    simp [add_comm]

theorem lift_of_apply' {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  congrArg (fun g : M →+ G => g m) (GrothendieckAddGroup.lift.symm_apply_apply f)

theorem exists_nsmul_one_eq_add' {ι : Type*} [Fintype ι] (x : ι →₀ ℕ) :
    ∃ (m : ℕ) (r : ι →₀ ℕ), m • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) = x + r := by
  classical
  refine ⟨∑ i, x i, ?_⟩
  have hle : x ≤ (∑ i, x i) • (∑ i, Finsupp.single i 1 : ι →₀ ℕ) := by
    intro i
    simp only [Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul, mul_one]
    exact Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨r, hr⟩ := exists_add_of_le hle
  exact ⟨r, hr⟩

/-- The group `Γ = ((ℕ^ι)ᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`. -/
abbrev Gam {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) : Type _ :=
  (GrothendieckAddGroup (ι →₀ ℕ) × GrothendieckAddGroup Q) ⧸
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
      (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range

/-- The image `Q₀` of `ℕ^ι × Q` in `Γ`. -/
noncomputable def q0 {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] (θ : P →+ Q)
    (ϑ : P →+ (ι →₀ ℕ)) : AddSubmonoid (Gam θ ϑ) :=
  AddMonoidHom.mrange ((QuotientAddGroup.mk' _).comp
    (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))

/-- The class of `(e₁ + ⋯ + e_n, 0)` in `Γ`. -/
noncomputable def uu {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [Fintype ι]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) : Gam θ ϑ :=
  QuotientAddGroup.mk (GrothendieckAddGroup.of (∑ i, Finsupp.single i 1 : ι →₀ ℕ),
    GrothendieckAddGroup.of (0 : Q))

theorem mk_mem_q0 {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (y : ι →₀ ℕ) (q : Q) :
    (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q) : Gam θ ϑ) ∈
      q0 θ ϑ :=
  ⟨(y, q), rfl⟩

theorem uu_mem {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q] [Fintype ι]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) : uu θ ϑ ∈ q0 θ ϑ :=
  mk_mem_q0 θ ϑ _ _


/-- The image of `φ` is the span of the monomials `χ^g`, `g ∈ Q₀`. -/
theorem mem_range_iff {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Algebra k[P] k[ι →₀ ℕ]] [Algebra k[P] k[Q]]
    [IsScalarTower k k[P] k[ι →₀ ℕ]] [IsScalarTower k k[P] k[Q]]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ))
    (φ : k[ι →₀ ℕ] ⊗[k[P]] k[Q] →ₐ[k] k[Gam θ ϑ])
    (hφ : ∀ (y : ι →₀ ℕ) (q : Q),
      φ ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q])) =
        single (QuotientAddGroup.mk (GrothendieckAddGroup.of y, GrothendieckAddGroup.of q)) 1)
    (a : k[Gam θ ϑ]) : a ∈ φ.range ↔ a ∈ supported k k (q0 θ ϑ : Set (Gam θ ϑ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    change φ x ∈ supported k k (q0 θ ϑ : Set (Gam θ ϑ))
    have hmon : ∀ (y : ι →₀ ℕ) (q : Q),
        φ ((single y (1 : k) : k[ι →₀ ℕ]) ⊗ₜ[k[P]] (single q (1 : k) : k[Q])) ∈
          supported k k (q0 θ ϑ : Set (Gam θ ϑ)) := by
      intro y q
      rw [hφ]
      exact single_mem_supported' (mk_mem_q0 θ ϑ y q) 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      induction f using AddMonoidAlgebra.induction_on generalizing g
      · rename_i m
        induction g using AddMonoidAlgebra.induction_on
        · rename_i n
          rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd, toAdd_ofAdd]
          exact hmon m n
        · rename_i x y hx hy
          rw [TensorProduct.tmul_add, map_add]
          exact add_mem hx hy
        · rename_i r x hx
          rw [TensorProduct.tmul_smul, map_smul]
          exact Submodule.smul_mem _ r hx
      · rename_i x y hx hy
        rw [TensorProduct.add_tmul, map_add]
        exact add_mem (hx g) (hy g)
      · rename_i r x hx
        rw [← TensorProduct.smul_tmul', map_smul]
        exact Submodule.smul_mem _ r (hx g)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  · intro ha
    have : supported k k (q0 θ ϑ : Set (Gam θ ϑ)) ≤ Subalgebra.toSubmodule φ.range := by
      rw [supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨g, ⟨⟨y, q⟩, rfl⟩, rfl⟩
      exact ⟨_, hφ y q⟩
    exact this ha

/-- The map `ℕ^ι × Q → Γ_f`. -/
noncomputable def piMap {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    (ι →₀ ℕ) × Q →+ Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ) :=
  (QuotientAddGroup.mk' _).comp ((QuotientAddGroup.mk' _).comp
    (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))

/-- The saturated pushout `Q''` as a submonoid of `Γ_f`. -/
noncomputable def satSub {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) :
    AddSubmonoid (Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) :=
  { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddMonoidHom.mrange (piMap θ ϑ)}
    zero_mem' := ⟨1, one_ne_zero, by simpa using (AddMonoidHom.mrange (piMap θ ϑ)).zero_mem⟩
    add_mem' := by
      rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
      exact (AddMonoidHom.mrange (piMap θ ϑ)).add_mem
        ((AddMonoidHom.mrange (piMap θ ϑ)).nsmul_mem hx n)
        ((AddMonoidHom.mrange (piMap θ ϑ)).nsmul_mem hy m) }

theorem mem_satSub_iff {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (x : Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) :
    x ∈ satSub θ ϑ ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ q ∈ q0 θ ϑ, n • x = QuotientAddGroup.mk q := by
  constructor
  · rintro ⟨n, hn, z, hz⟩
    exact ⟨n, hn, _, ⟨z, rfl⟩, hz.symm⟩
  · rintro ⟨n, hn, q, ⟨z, rfl⟩, h⟩
    exact ⟨n, hn, z, h.symm⟩

theorem mk_mem_satSub {P Q ι : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (θ : P →+ Q) (ϑ : P →+ (ι →₀ ℕ)) (y : ι →₀ ℕ) (q : Q) :
    (QuotientAddGroup.mk (QuotientAddGroup.mk (GrothendieckAddGroup.of y,
      GrothendieckAddGroup.of q) : Gam θ ϑ) : Gam θ ϑ ⧸ AddCommGroup.torsion (Gam θ ϑ)) ∈
      satSub θ ϑ :=
  (mem_satSub_iff θ ϑ _).2 ⟨1, one_ne_zero, _, mk_mem_q0 θ ϑ y q, by simp⟩

theorem finite_torsion (G : Type*) [AddCommGroup G] [hG : AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 hG
  haveI : Module.Finite ℤ (AddCommGroup.torsion G) := by
    have : Module.Finite ℤ (AddSubgroup.toIntSubmodule (AddCommGroup.torsion G)) := inferInstance
    exact this
  haveI : AddGroup.FG (AddCommGroup.torsion G) := Module.Finite.iff_addGroup_fg.1 inferInstance
  apply AddCommGroup.finite_of_fg_torsion
  intro x
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion _).1 x.2)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, Subtype.ext (by simpa using h)⟩

end Bridge






end Aux

end Helpers_lem_tzn1_base_change_chart_integral_closure
