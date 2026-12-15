module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_centred_chart_root_section`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_root_section` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_root_section

open TensorProduct



/-- If `L` is a submodule of a finitely generated free `ℤ`-module `Q`, every homomorphism `L → A`
becomes, after multiplication by some `N > 0`, the restriction of a homomorphism `Q → A`. -/
lemma exists_nsmul_extend {Q A : Type*} [AddCommGroup Q] [Module.Free ℤ Q]
    [Module.Finite ℤ Q] [AddCommGroup A] (L : Submodule ℤ Q) (κ : L →ₗ[ℤ] A) :
    ∃ (N : ℕ) (μ : Q →ₗ[ℤ] A), 0 < N ∧ ∀ x : L, μ x = N • κ x := by
  classical
  let b := Module.Free.chooseBasis ℤ Q
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b L
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h0
    have h1 := snf.snf i
    rw [h0, zero_smul] at h1
    exact snf.bN.ne_zero i (Subtype.ext h1)
  set Pn : ℕ := ∏ i, (snf.a i).natAbs with hPn
  have hPpos : 0 < Pn :=
    Finset.prod_pos (fun i _ => Int.natAbs_pos.2 (ha i))
  have hdvd : ∀ i, snf.a i ∣ (Pn : ℤ) := fun i =>
    Int.dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let c : Fin n → ℤ := fun i => (Pn : ℤ) / snf.a i
  have hc : ∀ i, snf.a i * c i = Pn := fun i => Int.mul_ediv_cancel' (hdvd i)
  let g : Module.Free.ChooseBasisIndex ℤ Q → A := fun j =>
    ∑ i, if snf.f i = j then c i • κ (snf.bN i) else 0
  have hg : ∀ i, g (snf.f i) = c i • κ (snf.bN i) := by
    intro i
    simp only [g]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk (snf.f.injective h))]
    · simp
  let μ : Q →ₗ[ℤ] A := snf.bM.constr ℤ g
  refine ⟨Pn, μ, hPpos, ?_⟩
  have key : μ ∘ₗ L.subtype = (Pn : ℤ) • κ := by
    refine snf.bN.ext (fun i => ?_)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply]
    rw [snf.snf i, map_smul, show μ (snf.bM (snf.f i)) = g (snf.f i) from
      snf.bM.constr_basis ℤ g _, hg, smul_smul, hc]
  intro x
  have := LinearMap.congr_fun key x
  simpa [natCast_zsmul] using this

/-- The map `G → G ⊗ ℚ`, `x ↦ 1 ⊗ x`. -/
noncomputable abbrev rootIota (G : Type*) [AddCommGroup G] : G →+ ℚ ⊗[ℤ] G :=
  (TensorProduct.mk ℤ ℚ G 1).toAddMonoidHom

/-- The subgroup `(1/N) K` of `G ⊗ ℚ`. -/
noncomputable abbrev rootKN {G : Type*} [AddCommGroup G] (K : AddSubgroup G) (N : ℕ) :
    AddSubgroup (ℚ ⊗[ℤ] G) :=
  (K.map (rootIota G)).comap (nsmulAddMonoidHom N)

lemma mem_rootKN_iff {G : Type*} [AddCommGroup G] (K : AddSubgroup G) (N : ℕ)
    (v : ℚ ⊗[ℤ] G) : v ∈ rootKN K N ↔ ∃ k ∈ K, rootIota G k = N • v := by
  simp [rootKN, AddSubgroup.mem_comap, AddSubgroup.mem_map]

lemma exists_zsmul_eq_zero_of_tmul_eq_zero {G : Type*} [AddCommGroup G] {x : G}
    (h : rootIota G x = 0) : ∃ s : ℤ, s ≠ 0 ∧ s • x = 0 := by
  have hl : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange ℤ G ℚ)
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ G 1)).1 h
  exact ⟨s, nonZeroDivisors.coe_ne_zero s, hs⟩

lemma mem_of_iota_mem_rootKN {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] {N : ℕ} (hN : 0 < N) {x : G}
    (h : rootIota G x ∈ rootKN K N) : x ∈ K := by
  obtain ⟨k, hk, e⟩ := (mem_rootKN_iff K N _).1 h
  have h0 : rootIota G (N • x - k) = 0 := by
    rw [map_sub, map_nsmul, e, sub_self]
  obtain ⟨s, hs, hsx⟩ := exists_zsmul_eq_zero_of_tmul_eq_zero h0
  have h1 := congrArg (QuotientAddGroup.mk' K) hsx
  rw [map_zsmul, map_sub, map_nsmul, map_zero] at h1
  have hk0 : QuotientAddGroup.mk' K k = 0 := (QuotientAddGroup.eq_zero_iff k).2 hk
  rw [hk0, sub_zero, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul] at h1
  have hne : s * (N : ℤ) ≠ 0 := mul_ne_zero hs (by exact_mod_cast hN.ne')
  have h2 := (IsAddTorsionFree.zsmul_eq_zero_iff_right hne).1 h1
  exact (QuotientAddGroup.eq_zero_iff x).1 h2

lemma iota_mem_rootKN {G : Type*} [AddCommGroup G] (K : AddSubgroup G) (N : ℕ) {k : G}
    (hk : k ∈ K) : rootIota G k ∈ rootKN K N := by
  rw [mem_rootKN_iff]
  exact ⟨N • k, K.nsmul_mem hk N, by rw [map_nsmul]⟩

lemma iota_mem_rootKN_iff {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] {N : ℕ} (hN : 0 < N) {x : G} :
    rootIota G x ∈ rootKN K N ↔ x ∈ K :=
  ⟨mem_of_iota_mem_rootKN K hN, iota_mem_rootKN K N⟩

lemma rootIota_add_mem_sup {G : Type*} [AddCommGroup G] (K : AddSubgroup G) (N : ℕ)
    (x : G) {t : ℚ ⊗[ℤ] G} (ht : t ∈ rootKN K N) :
    rootIota G x + t ∈ (rootIota G).range ⊔ rootKN K N :=
  AddSubgroup.mem_sup.2 ⟨rootIota G x, ⟨x, rfl⟩, t, ht, rfl⟩

lemma exists_rootPiN {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] {N : ℕ} (hN : 0 < N) :
    ∃ πN : ↥((rootIota G).range ⊔ rootKN K N) →+ G ⧸ K,
      (∀ (y : ↥((rootIota G).range ⊔ rootKN K N)) (x : G) (t : ℚ ⊗[ℤ] G), t ∈ rootKN K N →
        (y : ℚ ⊗[ℤ] G) = rootIota G x + t → πN y = (x : G ⧸ K)) ∧
      (∀ y : ↥((rootIota G).range ⊔ rootKN K N), πN y = 0 ↔
        (y : ℚ ⊗[ℤ] G) ∈ rootKN K N) := by
  let f : G × ↥(rootKN K N) →+ ↥((rootIota G).range ⊔ rootKN K N) :=
    ((rootIota G).coprod (rootKN K N).subtype).codRestrict _
      (fun p => rootIota_add_mem_sup K N p.1 p.2.2)
  have hf : ∀ p : G × ↥(rootKN K N), (f p : ℚ ⊗[ℤ] G) = rootIota G p.1 + p.2 := fun p => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ⟨x, rfl⟩, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hy
    exact ⟨(x, ⟨b, hb⟩), Subtype.ext (by rw [hf]; exact hab)⟩
  let g : G × ↥(rootKN K N) →+ G ⧸ K := (QuotientAddGroup.mk' K).comp (AddMonoidHom.fst _ _)
  have hker : f.ker ≤ g.ker := by
    intro p hp
    have h0 : (f p : ℚ ⊗[ℤ] G) = 0 := by rw [AddMonoidHom.mem_ker.1 hp]; rfl
    rw [hf] at h0
    have hx : rootIota G p.1 ∈ rootKN K N := by
      have : rootIota G p.1 = -(p.2 : ℚ ⊗[ℤ] G) := eq_neg_of_add_eq_zero_left h0
      rw [this]
      exact neg_mem p.2.2
    exact (QuotientAddGroup.eq_zero_iff p.1).2 ((iota_mem_rootKN_iff K hN).1 hx)
  let πN := f.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨g, hker⟩
  have hπ : ∀ p, πN (f p) = (p.1 : G ⧸ K) := fun p => by
    simp only [πN]
    rw [AddMonoidHom.liftOfRightInverse_comp_apply]
    rfl
  refine ⟨πN, ?_, ?_⟩
  · intro y x t ht hy
    have : y = f (x, ⟨t, ht⟩) := Subtype.ext (by rw [hf]; exact hy)
    rw [this, hπ]
  · intro y
    obtain ⟨p, rfl⟩ := hsurj y
    rw [hπ, hf, QuotientAddGroup.eq_zero_iff]
    constructor
    · intro hx
      exact add_mem (iota_mem_rootKN K N hx) p.2.2
    · intro h
      have : rootIota G p.1 ∈ rootKN K N := by
        have := sub_mem h (p.2.2)
        simpa using this
      exact (iota_mem_rootKN_iff K hN).1 this

lemma torsionFree_int_quotient {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] : Module.IsTorsionFree ℤ (G ⧸ K) :=
  ⟨fun r hr a b hab => by
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.1 hr
    have : r • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 ((IsAddTorsionFree.zsmul_eq_zero_iff_right hr0).1 this)⟩

lemma exists_rootLambda {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] [Module.Finite ℤ (G ⧸ K)] {E : Type*} (g : E → G)
    (hind : Function.Injective
      (Finsupp.linearCombination ℤ (fun e => ((g e : G) : G ⧸ K)))) :
    ∃ (N : ℕ) (_ : 0 < N) (s₀ : G ⧸ K →+ G) (lam : G ⧸ K →+ ℚ ⊗[ℤ] G),
      (∀ q, (s₀ q : G ⧸ K) = q) ∧ (∀ q, lam q ∈ rootKN K N) ∧
      ∀ e, rootIota G (s₀ ((g e : G) : G ⧸ K)) + lam ((g e : G) : G ⧸ K) = rootIota G (g e) := by
  haveI := torsionFree_int_quotient K
  haveI : Module.Free ℤ (G ⧸ K) := Module.free_of_finite_type_torsion_free'
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    (QuotientAddGroup.mk' K).toIntLinearMap (LinearMap.id) (QuotientAddGroup.mk'_surjective K)
  have hh' : ∀ q : G ⧸ K, ((h q : G) : G ⧸ K) = q := fun q => LinearMap.congr_fun hh q
  let s₀ : G ⧸ K →+ G := h.toAddMonoidHom
  let Θ : (E →₀ ℤ) →ₗ[ℤ] G ⧸ K := Finsupp.linearCombination ℤ (fun e => ((g e : G) : G ⧸ K))
  have hk : ∀ e, g e - s₀ ((g e : G) : G ⧸ K) ∈ K := fun e => by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
    exact sub_eq_zero.2 (hh' _).symm
  let kfam : E → K := fun e => ⟨g e - s₀ ((g e : G) : G ⧸ K), hk e⟩
  let κ' : (E →₀ ℤ) →ₗ[ℤ] K := Finsupp.linearCombination ℤ kfam
  let κ : LinearMap.range Θ →ₗ[ℤ] K :=
    κ'.comp (LinearEquiv.ofInjective Θ hind).symm.toLinearMap
  obtain ⟨N, μ, hN, hμ⟩ := exists_nsmul_extend (LinearMap.range Θ) κ
  have hμe : ∀ e, μ ((g e : G) : G ⧸ K) = N • kfam e := by
    intro e
    have := hμ (LinearEquiv.ofInjective Θ hind (Finsupp.single e 1))
    have h1 : κ (LinearEquiv.ofInjective Θ hind (Finsupp.single e 1)) = kfam e := by
      simp [κ, κ']
    have h2 : ((LinearEquiv.ofInjective Θ hind (Finsupp.single e 1) : LinearMap.range Θ) :
        G ⧸ K) = ((g e : G) : G ⧸ K) := by simp [Θ]
    rwa [h1, h2] at this
  let lam : G ⧸ K →+ ℚ ⊗[ℤ] G :=
    (DistribSMul.toAddMonoidHom (ℚ ⊗[ℤ] G) (1 / (N : ℚ))).comp
      ((rootIota G).comp (K.subtype.comp μ.toAddMonoidHom))
  have hlam : ∀ q, lam q = (1 / (N : ℚ)) • rootIota G (μ q : G) := fun q => rfl
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨N, hN, s₀, lam, fun q => hh' q, ?_, ?_⟩
  · intro q
    rw [mem_rootKN_iff]
    refine ⟨(μ q : G), (μ q).2, ?_⟩
    rw [hlam, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_one_div_cancel hNq, one_smul]
  · intro e
    rw [hlam, hμe]
    have : ((N • kfam e : K) : G) = N • (g e - s₀ ((g e : G) : G ⧸ K)) := rfl
    rw [this, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, one_div_mul_cancel hNq, one_smul,
      map_sub]
    abel

lemma grothendieck_lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m :=
  congrArg (fun g : M →+ G => g m) (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f)

lemma injective_linearCombination_of_injective_lift {E Q : Type*} [AddCommGroup Q]
    (v : E → Q) (ψ : (E →₀ ℕ) →+ Q) (hψv : ∀ e, ψ (Finsupp.single e 1) = v e)
    (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ)) :
    Function.Injective (Finsupp.linearCombination ℤ v) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro n hn
  let z : Algebra.GrothendieckAddGroup (E →₀ ℕ) :=
    n.sum fun e m => m • Algebra.GrothendieckAddGroup.of (Finsupp.single e 1)
  have h1 : Algebra.GrothendieckAddGroup.lift ψ z = Finsupp.linearCombination ℤ v n := by
    rw [Finsupp.linearCombination_apply]
    simp only [z]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr (fun e _ => ?_)
    rw [map_zsmul, grothendieck_lift_of, hψv]
  have hz : z = 0 := hψ (by rw [h1, hn, map_zero])
  ext e
  let c : Algebra.GrothendieckAddGroup (E →₀ ℕ) →+ ℤ :=
    Algebra.GrothendieckAddGroup.lift ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom e))
  have h2 : c z = n e := by
    simp only [z]
    rw [map_finsuppSum]
    simp only [map_zsmul, c, grothendieck_lift_of]
    simp [Finsupp.single_apply, Finsupp.sum]
    intro h
    exact h.symm
  have := h2
  rw [hz, map_zero] at this
  simpa using this.symm

/-- The general form of `exists_root_section_quotientAddGroup`, for an abelian group `G`, a
subgroup `K` with `G ⧸ K` torsion free and finitely generated, and a family `g` whose image in
`G ⧸ K` is linearly independent. -/
theorem root_section_aux {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    [IsAddTorsionFree (G ⧸ K)] [Module.Finite ℤ (G ⧸ K)] {E : Type*} (g : E → G)
    (hind : Function.Injective
      (Finsupp.linearCombination ℤ (fun e => ((g e : G) : G ⧸ K))))
    {P' : Type*} (φ : P' → G) :
    ∃ N : ℕ, 0 < N ∧
      ∃ (πN : ↥((rootIota G).range ⊔ rootKN K N) →+ G ⧸ K)
        (s : G ⧸ K →+ ↥((rootIota G).range ⊔ rootKN K N)),
        (∀ (y : ↥((rootIota G).range ⊔ rootKN K N)) (x : G) (t : ℚ ⊗[ℤ] G),
          t ∈ rootKN K N → (y : ℚ ⊗[ℤ] G) = rootIota G x + t → πN y = (x : G ⧸ K)) ∧
        (∀ y : ↥((rootIota G).range ⊔ rootKN K N), πN y = 0 ↔
          (y : ℚ ⊗[ℤ] G) ∈ rootKN K N) ∧
        (∀ e : E, (s ((g e : G) : G ⧸ K) : ℚ ⊗[ℤ] G) = rootIota G (g e)) ∧
        πN.comp s = AddMonoidHom.id _ ∧
        Set.BijOn (fun x : (G ⧸ K) × (ℚ ⊗[ℤ] G) ↦ (s x.1 : ℚ ⊗[ℤ] G) + x.2)
          (Set.range (fun p : P' ↦ ((φ p : G) : G ⧸ K)) ×ˢ
            ((rootKN K N : AddSubgroup (ℚ ⊗[ℤ] G)) : Set (ℚ ⊗[ℤ] G)))
          {y | ∃ p : P', ∃ t ∈ rootKN K N, rootIota G (φ p) + t = y} := by
  obtain ⟨N, hN, s₀, lam, hs₀, hlam, hse⟩ := exists_rootLambda K g hind
  obtain ⟨πN, hπ, hker⟩ := exists_rootPiN K hN
  let s : G ⧸ K →+ ↥((rootIota G).range ⊔ rootKN K N) :=
    ((rootIota G).comp s₀ + lam).codRestrict _ (fun q => rootIota_add_mem_sup K N (s₀ q) (hlam q))
  have hs : ∀ q, (s q : ℚ ⊗[ℤ] G) = rootIota G (s₀ q) + lam q := fun q => rfl
  have hπs : ∀ q, πN (s q) = q := fun q => by
    rw [hπ (s q) (s₀ q) (lam q) (hlam q) (hs q), hs₀]
  refine ⟨N, hN, πN, s, hπ, hker, ?_, ?_, ?_⟩
  · intro e
    rw [hs]
    exact hse e
  · ext q
    exact hπs q
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨q, v⟩ ⟨⟨p, hp⟩, hv⟩
      have hp' : ((φ p : G) : G ⧸ K) = q := hp
      have hk : s₀ q - φ p ∈ K := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs₀, ← hp', sub_self]
      refine ⟨p, rootIota G (s₀ q - φ p) + lam q + v,
        add_mem (add_mem (iota_mem_rootKN K N hk) (hlam q)) hv, ?_⟩
      show rootIota G (φ p) + (rootIota G (s₀ q - φ p) + lam q + v) = (s q : ℚ ⊗[ℤ] G) + v
      rw [hs, map_sub]
      abel
    · rintro ⟨q, v⟩ ⟨_, hv⟩ ⟨q', v'⟩ ⟨_, hv'⟩ h
      have h' : (s q : ℚ ⊗[ℤ] G) + v = (s q' : ℚ ⊗[ℤ] G) + v' := h
      have hmem : ((s (q - q') : ↥((rootIota G).range ⊔ rootKN K N)) : ℚ ⊗[ℤ] G) ∈
          rootKN K N := by
        rw [map_sub, AddSubgroup.coe_sub]
        have : (s q : ℚ ⊗[ℤ] G) - s q' = v' - v := by
          rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
        rw [this]
        exact sub_mem hv' hv
      have h0 := (hker _).2 hmem
      have hq : q - q' = 0 := by
        have := hπs (q - q')
        rw [h0] at this
        exact this.symm
      have hqq : q = q' := sub_eq_zero.1 hq
      subst hqq
      exact Prod.ext rfl (add_left_cancel h')
    · rintro y ⟨p, t, ht, rfl⟩
      set q : G ⧸ K := ((φ p : G) : G ⧸ K) with hq
      let y' : ↥((rootIota G).range ⊔ rootKN K N) :=
        ⟨rootIota G (φ p) + t, rootIota_add_mem_sup K N (φ p) ht⟩
      have hy' : πN y' = q := hπ y' (φ p) t ht rfl
      have hmem : ((y' - s q : ↥((rootIota G).range ⊔ rootKN K N)) : ℚ ⊗[ℤ] G) ∈
          rootKN K N := by
        apply (hker _).1
        rw [map_sub, hy', hπs, sub_self]
      refine ⟨(q, rootIota G (φ p) + t - (s q : ℚ ⊗[ℤ] G)), ⟨⟨p, rfl⟩, ?_⟩, ?_⟩
      · exact hmem
      · show (s q : ℚ ⊗[ℤ] G) + (rootIota G (φ p) + t - (s q : ℚ ⊗[ℤ] G)) =
          rootIota G (φ p) + t
        abel

end Helpers_lem_tzn1_centred_chart_root_section
