module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_formal_grading`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_formal_grading` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_formal_grading

universe u

open CategoryTheory AlgebraicGeometry
open AddMonoidAlgebra




section Aux


variable {𝒪 Q G : Type*} [CommRing 𝒪] [AddCommMonoid Q] [AddCommGroup G] [DecidableEq G]

lemma isHomogeneous_pow (φ : Q →+ G) {𝔑 : Ideal (AddMonoidAlgebra 𝒪 Q)}
    (h : 𝔑.IsHomogeneous (gradeBy 𝒪 φ)) (N : ℕ) : (𝔑 ^ N).IsHomogeneous (gradeBy 𝒪 φ) := by
  induction N with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | succ N ih => rw [pow_succ]; exact ih.mul h

lemma isHomogeneous_comap_pow (φ : Q →+ G) {I 𝔑 : Ideal (AddMonoidAlgebra 𝒪 Q)}
    (hI : I.IsHomogeneous (gradeBy 𝒪 φ)) (h𝔑 : 𝔑.IsHomogeneous (gradeBy 𝒪 φ)) (N : ℕ) :
    (((Ideal.map (Ideal.Quotient.mk I) 𝔑) ^ N).comap (Ideal.Quotient.mk I)).IsHomogeneous
      (gradeBy 𝒪 φ) := by
  rw [← Ideal.map_pow, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  have : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker
  rw [this]
  exact (isHomogeneous_pow φ h𝔑 N).sup hI

lemma component_sum (φ : Q →+ G) (b : G → AddMonoidAlgebra 𝒪 Q)
    (hb : ∀ γ, b γ ∈ gradeBy 𝒪 φ γ) (S : Finset G) (γ : G) (hγ : γ ∈ S) :
    ((DirectSum.decompose (gradeBy 𝒪 φ) (∑ γ' ∈ S, b γ')) γ : AddMonoidAlgebra 𝒪 Q) = b γ := by
  rw [DirectSum.decompose_sum, DFinsupp.finset_sum_apply]
  rw [AddSubmonoidClass.coe_finset_sum]
  rw [Finset.sum_eq_single γ]
  · exact DirectSum.decompose_of_mem_same _ (hb γ)
  · intro γ' _ hne
    exact DirectSum.decompose_of_mem_ne _ (hb γ') hne
  · intro h; exact absurd hγ h

/-- The abstract form of the formal grading: if `I` and `𝔑` are homogeneous ideals of a graded
monoid algebra and `P γ` are submodules of `R / I` matching the graded pieces, then every element
of the `𝔑 R / I`-adic completion is uniquely a convergent sum of elements of the closures of the
pieces. -/
theorem abstract_decomposition (φ : Q →+ G) {I 𝔑 : Ideal (AddMonoidAlgebra 𝒪 Q)}
    (hI : I.IsHomogeneous (gradeBy 𝒪 φ)) (h𝔑 : 𝔑.IsHomogeneous (gradeBy 𝒪 φ))
    {𝔫 : Ideal (AddMonoidAlgebra 𝒪 Q ⧸ I)} (h𝔫 : 𝔫 = Ideal.map (Ideal.Quotient.mk I) 𝔑)
    (P : G → Submodule 𝒪 (AddMonoidAlgebra 𝒪 Q ⧸ I))
    (hP₁ : ∀ γ, ∀ b ∈ gradeBy 𝒪 φ γ, Ideal.Quotient.mk I b ∈ P γ)
    (hP₂ : ∀ γ, ∀ a ∈ P γ, ∃ b ∈ gradeBy 𝒪 φ γ, Ideal.Quotient.mk I b = a)
    (x : AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I)) :
    ∃! h : G → AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I),
      (∀ γ (N : ℕ), ∃ a ∈ P γ,
        AdicCompletion.eval _ _ N (h γ - AdicCompletion.of _ _ a) = 0) ∧
      ∀ N : ℕ, ∃ S : Finset G, ∀ S' : Finset G, S ⊆ S' →
        AdicCompletion.eval _ _ N (x - ∑ γ ∈ S', h γ) = 0 := by
  classical
  have hH : ∀ N : ℕ, ((𝔫 ^ N).comap (Ideal.Quotient.mk I)).IsHomogeneous (gradeBy 𝒪 φ) := by
    subst h𝔫
    exact isHomogeneous_comap_pow φ hI h𝔑
  have hmem : ∀ (N : ℕ) (r : AddMonoidAlgebra 𝒪 Q),
      Ideal.Quotient.mk I r ∈ 𝔫 ^ N • (⊤ : Submodule (AddMonoidAlgebra 𝒪 Q ⧸ I)
        (AddMonoidAlgebra 𝒪 Q ⧸ I)) ↔ r ∈ (𝔫 ^ N).comap (Ideal.Quotient.mk I) := by
    intro N r
    rw [Ideal.mem_comap]
    simp [smul_eq_mul]
  have hevx : ∀ (f : AdicCompletion.AdicCauchySequence 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I)) N,
      AdicCompletion.eval 𝔫 _ N (AdicCompletion.mk 𝔫 _ f) = Submodule.Quotient.mk (f.1 N) := by
    intro f N
    rw [AdicCompletion.eval_apply, AdicCompletion.mk_apply_coe]; rfl
  have claim : ∀ h : G → AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I),
      (∀ γ (N : ℕ), ∃ a ∈ P γ,
        AdicCompletion.eval 𝔫 _ N (h γ - AdicCompletion.of 𝔫 _ a) = 0) →
      (∀ N : ℕ, ∃ S : Finset G, ∀ S' : Finset G, S ⊆ S' →
        AdicCompletion.eval 𝔫 _ N (x - ∑ γ ∈ S', h γ) = 0) →
      ∀ (N : ℕ) (r : AddMonoidAlgebra 𝒪 Q) (γ : G),
        AdicCompletion.eval 𝔫 _ N x = Submodule.Quotient.mk (Ideal.Quotient.mk I r) →
        AdicCompletion.eval 𝔫 _ N (h γ) = Submodule.Quotient.mk (Ideal.Quotient.mk I
          ((DirectSum.decompose (gradeBy 𝒪 φ) r γ : gradeBy 𝒪 φ γ) : AddMonoidAlgebra 𝒪 Q)) := by
    intro h hcl hconv N r γ hr
    obtain ⟨S, hS⟩ := hconv N
    have hS' := hS (insert γ S) (Finset.subset_insert _ _)
    choose a haP hab using fun γ' => hcl γ' N
    choose b hbg hbk using fun γ' => hP₂ γ' (a γ') (haP γ')
    have hev : ∀ γ', AdicCompletion.eval 𝔫 _ N (h γ') =
        Submodule.Quotient.mk (Ideal.Quotient.mk I (b γ')) := by
      intro γ'
      have := hab γ'
      rw [map_sub, AdicCompletion.eval_of, sub_eq_zero] at this
      rw [this, hbk]; rfl
    rw [map_sub, map_sum, hr] at hS'
    simp_rw [hev] at hS'
    have h1 : r - ∑ γ' ∈ insert γ S, b γ' ∈ (𝔫 ^ N).comap (Ideal.Quotient.mk I) := by
      rw [← hmem, map_sub, map_sum, ← Submodule.Quotient.mk_eq_zero]
      simpa [map_sub, map_sum] using hS'
    have h2 := hH N γ h1
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      component_sum φ b hbg _ γ (Finset.mem_insert_self _ _)] at h2
    rw [← hmem, map_sub, ← Submodule.Quotient.mk_eq_zero] at h2
    rw [hev γ]
    rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h2
    exact h2.symm
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective 𝔫 _ x
  choose F hF using fun N => Ideal.Quotient.mk_surjective (f.1 N)
  have hcau : ∀ (γ : G) (n : ℕ), Ideal.Quotient.mk I
      ((DirectSum.decompose (gradeBy 𝒪 φ) (F n) γ : gradeBy 𝒪 φ γ) : AddMonoidAlgebra 𝒪 Q) ≡
      Ideal.Quotient.mk I
      ((DirectSum.decompose (gradeBy 𝒪 φ) (F (n + 1)) γ : gradeBy 𝒪 φ γ) :
        AddMonoidAlgebra 𝒪 Q) [SMOD 𝔫 ^ n • (⊤ : Submodule (AddMonoidAlgebra 𝒪 Q ⧸ I)
          (AddMonoidAlgebra 𝒪 Q ⧸ I))] := by
    intro γ n
    have h0 := f.2 (Nat.le_succ n)
    rw [SModEq.sub_mem, ← hF n, ← hF (n + 1), ← map_sub, hmem] at h0
    have h3 := hH n γ h0
    rw [SModEq.sub_mem, ← map_sub, hmem]
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub] at h3
    exact h3
  let h : G → AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I) := fun γ =>
    AdicCompletion.mk 𝔫 _ (AdicCompletion.AdicCauchySequence.mk 𝔫 _ _ (hcau γ))
  have hev : ∀ γ N, AdicCompletion.eval 𝔫 _ N (h γ) = Submodule.Quotient.mk (Ideal.Quotient.mk I
      ((DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ : gradeBy 𝒪 φ γ) : AddMonoidAlgebra 𝒪 Q)) := by
    intro γ N
    exact hevx _ N
  have hcl : ∀ γ (N : ℕ), ∃ a ∈ P γ,
      AdicCompletion.eval 𝔫 _ N (h γ - AdicCompletion.of 𝔫 _ a) = 0 := by
    intro γ N
    refine ⟨Ideal.Quotient.mk I
      ((DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ : gradeBy 𝒪 φ γ) : AddMonoidAlgebra 𝒪 Q),
      hP₁ γ _ (DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ).2, ?_⟩
    rw [map_sub, hev, AdicCompletion.eval_of, sub_eq_zero]
    rfl
  have hconv : ∀ N : ℕ, ∃ S : Finset G, ∀ S' : Finset G, S ⊆ S' →
      AdicCompletion.eval 𝔫 _ N (AdicCompletion.mk 𝔫 _ f - ∑ γ ∈ S', h γ) = 0 := by
    intro N
    refine ⟨(DirectSum.decompose (gradeBy 𝒪 φ) (F N)).support, fun S' hS' => ?_⟩
    have hsum : ∑ γ ∈ S', ((DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ : gradeBy 𝒪 φ γ) :
        AddMonoidAlgebra 𝒪 Q) = F N := by
      refine (Finset.sum_subset hS' ?_).symm.trans
        (DirectSum.sum_support_decompose (gradeBy 𝒪 φ) (F N))
      intro γ _ hγ
      rw [DFinsupp.notMem_support_iff] at hγ
      rw [hγ]; rfl
    have key : ∑ γ ∈ S', AdicCompletion.eval 𝔫 _ N (h γ) = Submodule.Quotient.mk (f.1 N) := by
      simp_rw [hev]
      have : f.1 N = Ideal.Quotient.mk I (∑ γ ∈ S', ((DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ :
          gradeBy 𝒪 φ γ) : AddMonoidAlgebra 𝒪 Q)) := by rw [hsum, hF]
      rw [this, map_sum]
      exact (map_sum (Submodule.mkQ _) (fun γ => Ideal.Quotient.mk I
        ((DirectSum.decompose (gradeBy 𝒪 φ) (F N) γ : gradeBy 𝒪 φ γ) :
          AddMonoidAlgebra 𝒪 Q)) S').symm
    rw [map_sub, map_sum, hevx, key, sub_self]
  refine ⟨h, ⟨hcl, hconv⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  funext γ
  apply AdicCompletion.ext
  intro N
  rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, hev]
  exact claim y hy1 hy2 N (F N) γ (by rw [hevx, hF])

omit [DecidableEq G] in
lemma gradeBy_span_aux (φ : Q →+ G) (I : Ideal (AddMonoidAlgebra 𝒪 Q)) (γ : G) :
    (∀ b ∈ gradeBy 𝒪 φ γ, Ideal.Quotient.mk I b ∈ Submodule.span 𝒪
      ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 Q q)) '' {q | φ q = γ})) ∧
    (∀ a ∈ Submodule.span 𝒪
      ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 Q q)) '' {q | φ q = γ}),
      ∃ b ∈ gradeBy 𝒪 φ γ, Ideal.Quotient.mk I b = a) := by
  constructor
  · intro b hb
    have hb_eq : b = ∑ m ∈ b.coeff.support, (b.coeff m) • AddMonoidAlgebra.of' 𝒪 Q m := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_single b]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [AddMonoidAlgebra.of']
    rw [hb_eq, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk 𝒪, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hb m hm, rfl⟩)
  · intro a ha
    have hle : Submodule.span 𝒪
      ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 Q q)) '' {q | φ q = γ}) ≤
        Submodule.map (Ideal.Quotient.mkₐ 𝒪 I).toLinearMap (gradeBy 𝒪 φ γ) := by
      rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨AddMonoidAlgebra.of' 𝒪 Q q, ?_, rfl⟩
      have hq' : φ q = γ := hq
      rw [← hq']
      exact single_mem_gradeBy φ q 1
    obtain ⟨b, hb, rfl⟩ := hle ha
    exact ⟨b, hb, rfl⟩

omit [DecidableEq G] in
/-- The formal grading for the monoid algebra `𝒪[Q]`, graded by a monoid homomorphism `φ : Q → G`,
modulo the relations `χ^{e i} = u i` with `φ (e i) = 0`, completed at the ideal generated by `𝔪`
and the monomials `χ^q`, `q ≠ 0`. -/
theorem decomposition_of_monomial_grading {ι : Type*}
    (φ : Q →+ G) (𝔪 : Ideal 𝒪) (e : ι → Q) (u : ι → 𝒪) (he : ∀ i, φ (e i) = 0)
    {I : Ideal (AddMonoidAlgebra 𝒪 Q)}
    (hI : I = Ideal.span (Set.range fun i ↦ AddMonoidAlgebra.of' 𝒪 Q (e i) -
      algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) (u i)))
    {𝔫 : Ideal (AddMonoidAlgebra 𝒪 Q ⧸ I)}
    (h𝔫 : 𝔫 = Ideal.map (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q ⧸ I)) 𝔪 ⊔
      Ideal.span ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 Q q)) '' {q | q ≠ 0}))
    (x : AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I)) :
    ∃! h : G → AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 Q ⧸ I),
      (∀ γ (N : ℕ), ∃ a ∈ Submodule.span 𝒪
          ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 Q q)) '' {q | φ q = γ}),
        AdicCompletion.eval 𝔫 _ N (h γ - AdicCompletion.of 𝔫 _ a) = 0) ∧
      ∀ N : ℕ, ∃ S : Finset G, ∀ S' : Finset G, S ⊆ S' →
        AdicCompletion.eval 𝔫 _ N (x - ∑ γ ∈ S', h γ) = 0 := by
  classical
  have hIh : I.IsHomogeneous (gradeBy 𝒪 φ) := by
    rw [hI]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨0, sub_mem ?_ (SetLike.algebraMap_mem_graded _ _)⟩
    have := single_mem_gradeBy φ (e i) (1 : 𝒪)
    rw [he i] at this
    exact this
  have h𝔑 : (Ideal.map (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q)) 𝔪 ⊔
      Ideal.span (AddMonoidAlgebra.of' 𝒪 Q '' {q | q ≠ 0})).IsHomogeneous (gradeBy 𝒪 φ) := by
    refine Ideal.IsHomogeneous.sup ?_ ?_
    · refine Ideal.homogeneous_span _ _ ?_
      rintro _ ⟨r, _, rfl⟩
      exact ⟨0, SetLike.algebraMap_mem_graded _ _⟩
    · refine Ideal.homogeneous_span _ _ ?_
      rintro _ ⟨q, _, rfl⟩
      exact ⟨φ q, single_mem_gradeBy φ q 1⟩
  have h𝔫' : 𝔫 = Ideal.map (Ideal.Quotient.mk I) (Ideal.map (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q)) 𝔪 ⊔
      Ideal.span (AddMonoidAlgebra.of' 𝒪 Q '' {q | q ≠ 0})) := by
    rw [h𝔫, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_image]
    rfl
  exact abstract_decomposition φ hIh h𝔑 h𝔫' _ (fun γ => (gradeBy_span_aux φ I γ).1)
    (fun γ => (gradeBy_span_aux φ I γ).2) x

end Aux

end Helpers_lem_tzn1_or_formal_grading
