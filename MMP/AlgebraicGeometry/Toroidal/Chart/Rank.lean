module
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension

/-!
# The rank of a toroidal chart

Let `k` be a field, `B` a `k`-scheme with a divisor `D_B`, `f : W → B` a morphism of schemes, `D_W`
an ideal sheaf on `W` and `w` a point of `W`. Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart of
`f` at `w` (`ToroidalChartOverBase`), with base chart `(V, u_1, …, u_r)`, toric monoid `Q` and
`θ : ℕ^r → Q`, and put `G := Qᵍᵖ / θᵍᵖ(ℤ^r)`. Since `Qᵍᵖ` is free of finite rank `N` and `θᵍᵖ` is
injective, `G ≅ ℤ^{N - r} ⊕ T` with `T` finite, and every additive map from `T` into a field of
characteristic zero vanishes. Therefore `Hom_ℤ(G, K)` has dimension `N - r` over any field `K` of
characteristic zero, and `m + dim_K Hom_ℤ(G, K)` is the relative logarithmic dimension
`m + rank Qᵍᵖ - r` of `(V, u, Q, θ, m, φ, ψ)` (`ToroidalChartOverBase.relativeLogDimension`).

## Main results

* `ToroidalChartOverBase.m_add_finrank_addMonoidHom_eq_relativeLogDimension`:
  `m + dim_K Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), K) = m + rank Qᵍᵖ - r`.

## Implementation notes

* [AK00] states `m + dim_K Hom_ℤ(G, K) = m + rank Qᵍᵖ - r` for `K = ℂ`;
  `ToroidalChartOverBase.m_add_finrank_addMonoidHom_eq_relativeLogDimension` allows any field `K`
  of characteristic zero, independent of the base field `k`. Characteristic zero is needed, since
  in characteristic `p` the `p`-torsion of `G` contributes to `Hom_ℤ(G, K)`.
* `Hom_ℤ(G, K)` is the `K`-module `G →+ K` and `θᵍᵖ(ℤ^r)` is the range of
  `Algebra.GrothendieckAddGroup.lift (of ∘ θ)`, the group completion of `θ : ℕ^r → Q`.
* The dimension of `Hom_ℤ(G, K)` is computed from a Smith normal form of the subgroup
  `θᵍᵖ(ℤ^r)` of the free group `Qᵍᵖ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open AlgebraicGeometry

universe u v

namespace MMP

private theorem finrank_addMonoidHom_quotient_add_finrank {A : Type*} [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A]
    (S : AddSubgroup A) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K ((A ⧸ S) →+ K) + Module.finrank ℤ S.toIntSubmodule =
      Module.finrank ℤ A := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b S.toIntSubmodule
  have hS : Module.finrank ℤ S.toIntSubmodule = n :=
    Module.finrank_eq_card_basis snf.bN |>.trans (by simp)
  have hA : Module.finrank ℤ A = Fintype.card (Module.Free.ChooseBasisIndex ℤ A) :=
    Module.finrank_eq_card_basis snf.bM
  have ha : ∀ j, (snf.a j : K) ≠ 0 := by
    intro j h
    have h0 : snf.a j = 0 := by exact_mod_cast h
    apply snf.bN.ne_zero j
    apply Subtype.ext
    rw [snf.snf j, h0, zero_smul]; rfl
  let L : ((A ⧸ S) →+ K) →ₗ[K] (Module.Free.ChooseBasisIndex ℤ A → K) :=
    { toFun := fun φ i => φ (QuotientAddGroup.mk (snf.bM i))
      map_add' := fun φ ψ => by ext i; rfl
      map_smul' := fun c φ => by ext i; rfl }
  have hLinj : Function.Injective L := by
    intro φ ψ h
    refine QuotientAddGroup.addMonoidHom_ext S ?_
    have := snf.bM.ext (f₁ := (φ.comp (QuotientAddGroup.mk' S)).toIntLinearMap)
      (f₂ := (ψ.comp (QuotientAddGroup.mk' S)).toIntLinearMap) (fun i => congrFun h i)
    ext x
    exact DFunLike.congr_fun this x
  have hmemS : ∀ j, ((snf.bN j : S.toIntSubmodule) : A) ∈ S := fun j => (snf.bN j).2
  have hrange : LinearMap.range L = LinearMap.ker (LinearMap.funLeft K K snf.f) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨φ, rfl⟩
      ext j
      have h1 : φ (QuotientAddGroup.mk ((snf.bN j : S.toIntSubmodule) : A)) = 0 := by
        rw [(QuotientAddGroup.eq_zero_iff _).2 (hmemS j)]; exact map_zero _
      rw [snf.snf j] at h1
      have h2 : (snf.a j : K) * φ (QuotientAddGroup.mk (snf.bM (snf.f j))) = 0 := by
        rw [← zsmul_eq_mul, ← map_zsmul]
        rw [← h1]; rfl
      exact (mul_eq_zero.1 h2).resolve_left (ha j)
    · intro hv
      let ψ : A →ₗ[ℤ] K := snf.bM.constr ℤ v
      have hψ : ∀ i, ψ (snf.bM i) = v i := fun i => snf.bM.constr_basis ℤ v i
      have hv' : ∀ j, v (snf.f j) = 0 := fun j => congrFun hv j
      have hψS : ∀ s ∈ S, ψ.toAddMonoidHom s = 0 := by
        intro s hs
        have hrep := snf.bN.sum_repr ⟨s, hs⟩
        have : s = ∑ j, (snf.bN.repr ⟨s, hs⟩ j) • ((snf.bN j : S.toIntSubmodule) : A) := by
          have h3 := congrArg Subtype.val hrep
          simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
          exact h3.symm
        rw [this]
        simp only [LinearMap.toAddMonoidHom_coe, map_sum, map_smul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [snf.snf j, map_smul, hψ, hv', smul_zero, smul_zero]
      refine ⟨QuotientAddGroup.lift S ψ.toAddMonoidHom hψS, ?_⟩
      ext i
      exact hψ i
  have h1 : Module.finrank K ((A ⧸ S) →+ K) =
      Module.finrank K (LinearMap.ker (LinearMap.funLeft K K snf.f)) := by
    rw [← hrange, LinearMap.finrank_range_of_inj hLinj]
  have hsurj := LinearMap.funLeft_surjective_of_injective K K snf.f snf.f.injective
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K snf.f)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
  simp at h2
  rw [h1, hS, hA]
  omega

private lemma lift_of_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

private lemma exists_of_sub_aux {M : Type*} [AddCommMonoid M]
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

private lemma lift_injective_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux x
  rw [map_sub, lift_of_aux, lift_of_aux, sub_eq_zero] at hx
  rw [hf hx, sub_self]

/-- The group completion of `ι →₀ ℕ` has rank `|ι|`. -/
private lemma finrank_grothendieck_finsupp_nat (ι : Type*) [Fintype ι] :
    Module.finrank ℤ (Algebra.GrothendieckAddGroup (ι →₀ ℕ)) = Fintype.card ι := by
  let π : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hπ : ∀ m, π (Algebra.GrothendieckAddGroup.of m) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) m := lift_of_aux _
  have hinj : Function.Injective π :=
    lift_injective_aux _ (Finsupp.mapRange_injective _ (map_zero _) Nat.cast_injective)
  have hsurj : Function.Surjective π := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, map_add _ _ _⟩
    | single i n =>
      refine ⟨n • Algebra.GrothendieckAddGroup.of (Finsupp.single i 1), ?_⟩
      rw [map_zsmul, hπ]
      ext j
      by_cases h : i = j <;> simp [Finsupp.single_apply, h]
  rw [(LinearEquiv.ofBijective π.toIntLinearMap ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_finsupp_self]

/-- The group completion of a toric monoid is a free abelian group of finite rank. -/
private lemma free_finite_grothendieck (Q : Type*) [AddCommMonoid Q] [IsToricAddMonoid Q] :
    Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) ∧
      Module.Free ℤ (Algebra.GrothendieckAddGroup Q) := by
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  have htf : ∀ (n : ℕ) (x : Algebra.GrothendieckAddGroup Q), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hx
    have hx' : x ∈ Set.range (Algebra.GrothendieckAddGroup.of (M := Q)) := by
      refine IsToricAddMonoid.mem_range_of_nsmul_mem_range x hn ?_
      rw [hx]; exact ⟨0, map_zero _⟩
    obtain ⟨q, rfl⟩ := hx'
    have h1 : Algebra.GrothendieckAddGroup.of (n • q) =
        Algebra.GrothendieckAddGroup.of (n • (0 : Q)) := by
      rw [map_nsmul, map_nsmul, map_zero, hx, smul_zero]
    have h2 := Algebra.GrothendieckAddGroup.of_injective h1
    have h3 : q = 0 := HasUniqueDiv.nsmul_right_injective hn (by simpa using h2)
    rw [h3, map_zero]
  have : NoZeroSMulDivisors ℤ (Algebra.GrothendieckAddGroup Q) := by
    refine ⟨fun {c x} hcx => ?_⟩
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    · right
      apply htf c.natAbs x (by simpa using hc)
      rcases Int.natAbs_eq c with h' | h' <;> (rw [h'] at hcx; simpa using hcx)
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

/-- For a toroidal chart `(V, u, Q, θ, m, φ, ψ)` and a field `K` of characteristic zero,
`m + dim_K Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), K)` is the relative logarithmic dimension of the chart. -/
@[mmp "lem_tzn1_log_derivations_chart_rank"]
public theorem ToroidalChartOverBase.m_add_finrank_addMonoidHom_eq_relativeLogDimension
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (K : Type v) [Field K] [CharZero K] :
    c.m + Module.finrank K
      ((Algebra.GrothendieckAddGroup c.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ K) =
      c.relativeLogDimension := by
  classical
  obtain ⟨hfin, hfree⟩ := free_finite_grothendieck c.Q
  set φ := Algebra.GrothendieckAddGroup.lift
    ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) with hφ
  have h := finrank_addMonoidHom_quotient_add_finrank φ.range K
  have hrk : LinearMap.range φ.toIntLinearMap = φ.range.toIntSubmodule := by
    ext x; simp
  have hr : Module.finrank ℤ φ.range.toIntSubmodule = c.r := by
    rw [← hrk, ← (LinearEquiv.ofInjective φ.toIntLinearMap c.injective_gp).finrank_eq,
      finrank_grothendieck_finsupp_nat]
    simp
  change c.m + _ = c.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) - c.r
  omega

end MMP
