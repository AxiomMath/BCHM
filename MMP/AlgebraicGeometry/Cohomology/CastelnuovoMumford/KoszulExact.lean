module
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulComplex

/-!
# Exactness of the Koszul complex of a surjection

Let `X` be a scheme, `A` an invertible `𝒪_X`-module and `u : 𝒪_X^{⊕ι} ⟶ A` a homomorphism
from the free module with finite basis `(eᵢ)_{i ∈ ι}`, with `sᵢ = u(eᵢ)` and Koszul complex
`K_•(u)` (`Positivity.koszulComplex`).
If `u` is surjective, then for every `𝒪_X`-module `𝓕` the complex
`0 → K_N(u) ⊗ 𝓕 → ⋯ → K_1(u) ⊗ 𝓕 → K_0(u) ⊗ 𝓕 → 0` is exact, where `N = #ι`.

## Main results

* `Positivity.koszulComplex_tensor_exact`: the Koszul complex of a surjection
  `u : 𝒪_X^{⊕ι} ⟶ A`, tensored with any `𝒪_X`-module, is exact.

## Implementation notes

The tensor product is `Stacks.SheafOfModules.Tensor.sheafTensor`, which is also used to build
`Positivity.koszulComplex`, and `K_p(u) ⊗ 𝓕` is its value at `(K_p(u), 𝓕)`.
Exactness is stated degreewise: for every `p`, the two composable maps
`K_{p+2}(u) ⊗ 𝓕 ⟶ K_{p+1}(u) ⊗ 𝓕 ⟶ K_p(u) ⊗ 𝓕` form an exact sequence
(`CategoryTheory.ComposableArrows.Exact`, which includes that the composite is zero), and
`K_1(u) ⊗ 𝓕 ⟶ K_0(u) ⊗ 𝓕` is an epimorphism. Since `K_p(u) = 0` for `p > N`, this is the
exactness of `0 → K_N(u) ⊗ 𝓕 → ⋯ → K_0(u) ⊗ 𝓕 → 0` at every term, including injectivity at
`K_N(u) ⊗ 𝓕`.
The degreewise form needs no additivity of `- ⊗ 𝓕`; the tensored chain complex is obtained
from it with `ChainComplex.of`, the condition `d ∘ d = 0` being part of the exactness.

Exactness is checked on stalks, where `A_x` is free of rank one over the local ring `𝒪_{X,x}`,
so that some `s_j = u(e_j)` generates `A_x`. `Positivity.koszulComplex` is built from a cube of
tensor products, a functor on the opposite of the poset of subsets of `ι`; its contractions in
direction `j` are then isomorphisms, and `ω ⊗ σ ↦ (e_j ∧ ω) ⊗ s_j⁻¹ σ` is a contracting
homotopy. This holds for an arbitrary cube of objects of a preadditive category in which the
contractions along `j` are invertible, and is transported along the additive functor
`M ↦ (M ⊗ 𝓕)_x` to modules over the stalk.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*, proof of Theorem 1.8.3]
* [Stacks, Tag 0623]
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Stacks.Ample

universe u

namespace MMP.Positivity

namespace KoszulExactAux

universe v₁ u₁

/-! ### The contracting homotopy of a cube in a preadditive category -/

section Cube

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [Preadditive 𝒟] [HasFiniteBiproducts 𝒟]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

private noncomputable abbrev kzObj (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (p : ℕ) : 𝒟 :=
  ⨁ fun S : {S : Finset ι // S.card = p} => F.obj (OrderDual.toDual S.1)

private noncomputable def dEnt (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (S S' : Finset ι) :
    F.obj (OrderDual.toDual S) ⟶ F.obj (OrderDual.toDual S') :=
  if h : S' ⊆ S then
        (∑ x ∈ S \ S', (-1 : ℤ) ^ (S'.filter (· < x)).card) •
          F.map (homOfLE (OrderDual.toDual_le_toDual.2 h))
      else 0

private noncomputable def kzD (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (p : ℕ) : kzObj F (p + 1) ⟶ kzObj F p :=
  biproduct.desc fun S => biproduct.lift fun S' => dEnt F S.1 S'.1

private noncomputable def hEnt (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (j : ι)
    (r : ∀ S : Finset ι, F.obj (OrderDual.toDual S) ⟶ F.obj (OrderDual.toDual (insert j S)))
    (S S' : Finset ι) : F.obj (OrderDual.toDual S) ⟶ F.obj (OrderDual.toDual S') :=
  if h : j ∉ S ∧ S' = insert j S then
    ((-1 : ℤ) ^ (S.filter (· < j)).card) • (r S ≫ eqToHom (by rw [h.2]))
  else 0

private noncomputable def kzH (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (j : ι)
    (r : ∀ S : Finset ι, F.obj (OrderDual.toDual S) ⟶ F.obj (OrderDual.toDual (insert j S)))
    (p : ℕ) : kzObj F p ⟶ kzObj F (p + 1) :=
  biproduct.desc fun S => biproduct.lift fun S' => hEnt F j r S.1 S'.1

variable (F : (Finset ι)ᵒᵈ ⥤ 𝒟) (j : ι)
  (r : ∀ S : Finset ι, F.obj (OrderDual.toDual S) ⟶ F.obj (OrderDual.toDual (insert j S)))

private theorem comp_hd (p : ℕ) (S₁ S₂ : {S : Finset ι // S.card = p}) :
    biproduct.ι _ S₁ ≫ kzH F j r p ≫ kzD F p ≫ biproduct.π _ S₂ =
      ∑ M : {S : Finset ι // S.card = p + 1}, hEnt F j r S₁.1 M.1 ≫ dEnt F M.1 S₂.1 := by
  simp only [kzH, kzD, kzObj, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_desc_assoc,
    biproduct.lift_π, Preadditive.sum_comp]

private theorem comp_dh (q : ℕ) (S₁ S₂ : {S : Finset ι // S.card = q + 1}) :
    biproduct.ι _ S₁ ≫ kzD F q ≫ kzH F j r q ≫ biproduct.π _ S₂ =
      ∑ N : {S : Finset ι // S.card = q}, dEnt F S₁.1 N.1 ≫ hEnt F j r N.1 S₂.1 := by
  simp only [kzH, kzD, kzObj, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_desc_assoc,
    biproduct.lift_π, Preadditive.sum_comp]

private theorem sum_hd (p : ℕ) (S₁ S₂ : {S : Finset ι // S.card = p}) :
    ∑ M : {S : Finset ι // S.card = p + 1}, hEnt F j r S₁.1 M.1 ≫ dEnt F M.1 S₂.1 =
      if _ : j ∉ S₁.1 then hEnt F j r S₁.1 (insert j S₁.1) ≫ dEnt F (insert j S₁.1) S₂.1
      else 0 := by
  by_cases hj : j ∉ S₁.1
  · rw [dif_pos hj]
    have hc : (insert j S₁.1).card = p + 1 := by rw [Finset.card_insert_of_notMem hj, S₁.2]
    refine Finset.sum_eq_single_of_mem
      (⟨insert j S₁.1, hc⟩ : {S : Finset ι // S.card = p + 1}) (Finset.mem_univ _) ?_
    intro M _ hM
    have : hEnt F j r S₁.1 M.1 = 0 := by
      unfold hEnt; rw [dif_neg]; rintro ⟨_, h⟩; exact hM (Subtype.ext h)
    rw [this, zero_comp]
  · rw [dif_neg hj]
    refine Finset.sum_eq_zero fun M _ => ?_
    have : hEnt F j r S₁.1 M.1 = 0 := by
      unfold hEnt; rw [dif_neg]; rintro ⟨h, _⟩; exact hj h
    rw [this, zero_comp]

private theorem sum_dh (q : ℕ) (S₁ S₂ : {S : Finset ι // S.card = q + 1}) :
    ∑ N : {S : Finset ι // S.card = q}, dEnt F S₁.1 N.1 ≫ hEnt F j r N.1 S₂.1 =
      if _ : j ∈ S₂.1 then dEnt F S₁.1 (S₂.1.erase j) ≫ hEnt F j r (S₂.1.erase j) S₂.1
      else 0 := by
  by_cases hj : j ∈ S₂.1
  · rw [dif_pos hj]
    have hc : (S₂.1.erase j).card = q := by rw [Finset.card_erase_of_mem hj, S₂.2]; rfl
    refine Finset.sum_eq_single_of_mem
      (⟨S₂.1.erase j, hc⟩ : {S : Finset ι // S.card = q}) (Finset.mem_univ _) ?_
    intro N _ hN
    have : hEnt F j r N.1 S₂.1 = 0 := by
      unfold hEnt; rw [dif_neg]; rintro ⟨hjN, h⟩; apply hN
      apply Subtype.ext
      show N.1 = S₂.1.erase j
      rw [h, Finset.erase_insert hjN]
    rw [this, comp_zero]
  · rw [dif_neg hj]
    refine Finset.sum_eq_zero fun N _ => ?_
    have : hEnt F j r N.1 S₂.1 = 0 := by
      unfold hEnt; rw [dif_neg]; rintro ⟨_, h⟩; apply hj; rw [h]; exact Finset.mem_insert_self _ _
    rw [this, comp_zero]

private theorem dEnt_insert (S : Finset ι) (x : ι) (hx : x ∉ S) :
    dEnt F (insert x S) S = ((-1 : ℤ) ^ (S.filter (· < x)).card) •
      F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert x S))) := by
  unfold dEnt
  rw [dif_pos (Finset.subset_insert x S)]
  have : insert x S \ S = {x} := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [this, Finset.sum_singleton]

private theorem hEnt_insert (S : Finset ι) (hj : j ∉ S) :
    hEnt F j r S (insert j S) = ((-1 : ℤ) ^ (S.filter (· < j)).card) • r S := by
  unfold hEnt
  rw [dif_pos ⟨hj, rfl⟩]
  simp

private theorem neg_one_pow_mul_self (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

private theorem dEnt_of_sdiff {S S' : Finset ι} {x : ι} (h : S' ⊆ S) (hx : S \ S' = {x}) :
    dEnt F S S' = ((-1 : ℤ) ^ (S'.filter (· < x)).card) •
      F.map (homOfLE (OrderDual.toDual_le_toDual.2 h)) := by
  unfold dEnt
  rw [dif_pos h, hx, Finset.sum_singleton]

variable
  (hr₁ : ∀ S : Finset ι, j ∉ S →
    r S ≫ F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S))) = 𝟙 _)
  (hr₂ : ∀ S : Finset ι, j ∉ S →
    F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S))) ≫ r S = 𝟙 _)

include hr₁ in
private theorem diag_in (S : Finset ι) (hj : j ∉ S) :
    hEnt F j r S (insert j S) ≫ dEnt F (insert j S) S = 𝟙 _ := by
  rw [hEnt_insert F j r S hj, dEnt_insert F S j hj, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul, hr₁ S hj, neg_one_pow_mul_self, one_smul]

include hr₂ in
private theorem diag_out (N : Finset ι) (hj : j ∉ N) :
    dEnt F (insert j N) N ≫ hEnt F j r N (insert j N) = 𝟙 _ := by
  rw [hEnt_insert F j r N hj, dEnt_insert F N j hj, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_smul, hr₂ N hj, mul_comm, neg_one_pow_mul_self, one_smul]

include hr₁ hr₂ in
private theorem off_diag (N : Finset ι) (y : ι) (hy : y ∉ N) (hjN : j ∉ N) (hyj : y ≠ j) :
    hEnt F j r (insert y N) (insert j (insert y N)) ≫
        dEnt F (insert j (insert y N)) (insert j N) +
      dEnt F (insert y N) N ≫ hEnt F j r N (insert j N) = 0 := by
  have hj1 : j ∉ insert y N := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hyj.symm, hjN⟩
  have hsub : insert j N ⊆ insert j (insert y N) :=
    Finset.insert_subset_insert j (Finset.subset_insert y N)
  have hsd : insert j (insert y N) \ insert j N = {y} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hcomm : r (insert y N) ≫ F.map (homOfLE (OrderDual.toDual_le_toDual.2 hsub)) =
      F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert y N))) ≫ r N := by
    calc r (insert y N) ≫ F.map (homOfLE (OrderDual.toDual_le_toDual.2 hsub))
        = r (insert y N) ≫ F.map (homOfLE (OrderDual.toDual_le_toDual.2 hsub)) ≫
            (F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j N))) ≫ r N) := by
          rw [hr₂ N hjN, Category.comp_id]
      _ = (r (insert y N) ≫
            F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j (insert y N))))) ≫
            F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert y N))) ≫ r N := by
          simp only [Category.assoc, ← F.map_comp_assoc]
          congr 3
      _ = _ := by rw [hr₁ _ hj1, Category.id_comp]
  rw [hEnt_insert F j r _ hj1, hEnt_insert F j r N hjN, dEnt_of_sdiff F hsub hsd,
    dEnt_insert F N y hy, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, smul_smul, hcomm, ← add_smul]
  have : ((-1 : ℤ) ^ ((insert y N).filter (· < j)).card *
      (-1) ^ ((insert j N).filter (· < y)).card +
      (-1) ^ (N.filter (· < y)).card * (-1) ^ (N.filter (· < j)).card) = 0 := by
    have e1 : ¬ y ∈ N.filter (· < j) := fun h => hy (Finset.mem_filter.1 h).1
    have e2 : ¬ j ∈ N.filter (· < y) := fun h => hjN (Finset.mem_filter.1 h).1
    rcases lt_or_gt_of_ne hyj with h | h
    · rw [Finset.filter_insert, Finset.filter_insert, if_pos h, if_neg (not_lt.2 h.le),
        Finset.card_insert_of_notMem e1]
      ring
    · rw [Finset.filter_insert, Finset.filter_insert, if_neg (not_lt.2 h.le), if_pos h,
        Finset.card_insert_of_notMem e2]
      ring
  rw [this, zero_smul]

include hr₂ in
private theorem diag_out' (S : Finset ι) (hj : j ∈ S) :
    dEnt F S (S.erase j) ≫ hEnt F j r (S.erase j) S = 𝟙 _ := by
  obtain ⟨N, hjN, rfl⟩ : ∃ N, j ∉ N ∧ S = insert j N :=
    ⟨S.erase j, Finset.notMem_erase j S, (Finset.insert_erase hj).symm⟩
  have := diag_out F j r hr₂ N hjN
  rw [Finset.erase_insert hjN]
  exact this

include hr₁ hr₂ in
private theorem cross (S₁ S₂ : Finset ι) (hne : S₁ ≠ S₂) (hcard : S₁.card = S₂.card) :
    (if _ : j ∉ S₁ then hEnt F j r S₁ (insert j S₁) ≫ dEnt F (insert j S₁) S₂ else 0) +
      (if _ : j ∈ S₂ then dEnt F S₁ (S₂.erase j) ≫ hEnt F j r (S₂.erase j) S₂ else 0) = 0 := by
  by_cases hc : j ∉ S₁ ∧ j ∈ S₂ ∧ S₂.erase j ⊆ S₁
  · obtain ⟨hj1, hj2, hsub⟩ := hc
    obtain ⟨N, hjN, rfl⟩ : ∃ N, j ∉ N ∧ S₂ = insert j N :=
      ⟨S₂.erase j, Finset.notMem_erase j S₂, (Finset.insert_erase hj2).symm⟩
    rw [Finset.erase_insert hjN] at hsub
    have hcN : (S₁ \ N).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_insert_of_notMem hjN]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcN
    have hyS₁ : y ∈ S₁ \ N := by rw [hy]; exact Finset.mem_singleton_self y
    have hS₁ : S₁ = insert y N := by
      rw [← Finset.union_sdiff_of_subset hsub, hy, Finset.union_comm, ← Finset.insert_eq]
    have hyN : y ∉ N := (Finset.mem_sdiff.1 hyS₁).2
    have hyj : y ≠ j := fun h => hj1 (h ▸ (Finset.mem_sdiff.1 hyS₁).1)
    subst hS₁
    rw [dif_pos hj1, dif_pos (Finset.mem_insert_self _ _), Finset.erase_insert hjN]
    exact off_diag F j r hr₁ hr₂ N y hyN hjN hyj
  · have key1 : j ∉ S₁ → S₂ ⊆ insert j S₁ → False := by
      intro hj1 hsub
      by_cases hj2 : j ∈ S₂
      · refine hc ⟨hj1, hj2, ?_⟩
        intro z hz
        obtain ⟨hzj, hz2⟩ := Finset.mem_erase.1 hz
        rcases Finset.mem_insert.1 (hsub hz2) with h | h
        · exact absurd h hzj
        · exact h
      · have : S₂ ⊆ S₁ := (Finset.subset_insert_iff_of_notMem hj2).1 hsub
        exact hne (Finset.eq_of_subset_of_card_le this hcard.le).symm
    have key2 : j ∈ S₂ → S₂.erase j ⊆ S₁ → False := by
      intro hj2 hsub
      by_cases hj1 : j ∈ S₁
      · have : S₂ ⊆ S₁ := by
          intro z hz
          by_cases hzj : z = j
          · rw [hzj]; exact hj1
          · exact hsub (Finset.mem_erase.2 ⟨hzj, hz⟩)
        exact hne (Finset.eq_of_subset_of_card_le this hcard.le).symm
      · exact hc ⟨hj1, hj2, hsub⟩
    have h1 : (if _ : j ∉ S₁ then hEnt F j r S₁ (insert j S₁) ≫ dEnt F (insert j S₁) S₂
        else 0) = 0 := by
      by_cases hj1 : j ∉ S₁
      · rw [dif_pos hj1]
        have : dEnt F (insert j S₁) S₂ = 0 := by
          unfold dEnt; rw [dif_neg]; exact key1 hj1
        rw [this, comp_zero]
      · rw [dif_neg hj1]
    have h2 : (if _ : j ∈ S₂ then dEnt F S₁ (S₂.erase j) ≫ hEnt F j r (S₂.erase j) S₂
        else 0) = 0 := by
      by_cases hj2 : j ∈ S₂
      · rw [dif_pos hj2]
        have : dEnt F S₁ (S₂.erase j) = 0 := by
          unfold dEnt; rw [dif_neg]; exact key2 hj2
        rw [this, zero_comp]
      · rw [dif_neg hj2]
    rw [h1, h2, add_zero]

include hr₁ hr₂ in
private theorem homotopy_succ (q : ℕ) :
    kzH F j r (q + 1) ≫ kzD F (q + 1) + kzD F q ≫ kzH F j r q = 𝟙 (kzObj F (q + 1)) := by
  refine biproduct.hom_ext' _ _ fun S₁ => biproduct.hom_ext _ _ fun S₂ => ?_
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, comp_hd, comp_dh,
    Category.comp_id, Category.id_comp, biproduct.ι_π]
  rw [sum_hd, sum_dh]
  by_cases h : S₁ = S₂
  · subst h
    rw [dif_pos rfl, eqToHom_refl]
    by_cases hj : j ∈ S₁.1
    · rw [dif_neg (not_not.2 hj), dif_pos hj, zero_add]
      exact diag_out' F j r hr₂ _ hj
    · rw [dif_pos hj, dif_neg hj, add_zero]
      exact diag_in F j r hr₁ _ hj
  · rw [dif_neg h]
    exact cross F j r hr₁ hr₂ S₁.1 S₂.1 (fun h' => h (Subtype.ext h')) (by rw [S₁.2, S₂.2])

include hr₁ in
private theorem homotopy_zero :
    kzH F j r 0 ≫ kzD F 0 = 𝟙 (kzObj F 0) := by
  refine biproduct.hom_ext' _ _ fun S₁ => biproduct.hom_ext _ _ fun S₂ => ?_
  simp only [Category.assoc, comp_hd, Category.comp_id, Category.id_comp, biproduct.ι_π]
  rw [sum_hd]
  have h : S₁ = S₂ := Subtype.ext (by
    rw [Finset.card_eq_zero.1 S₁.2, Finset.card_eq_zero.1 S₂.2])
  subst h
  have hj : j ∉ S₁.1 := by rw [Finset.card_eq_zero.1 S₁.2]; simp
  rw [dif_pos hj, dif_pos rfl, eqToHom_refl]
  exact diag_in F j r hr₁ _ hj

end Cube

/-! ### Transport along an additive functor -/

section Transport

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [Preadditive 𝒞] [HasFiniteBiproducts 𝒞]
  {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasFiniteBiproducts 𝒟]
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  (G : 𝒞 ⥤ 𝒟) [G.Additive] (F : (Finset ι)ᵒᵈ ⥤ 𝒞)

private theorem dEnt_map (S S' : Finset ι) : dEnt (F ⋙ G) S S' = G.map (dEnt F S S') := by
  unfold dEnt
  split_ifs
  · simp [Functor.map_zsmul]
  · simp

private noncomputable def kzObjIso (p : ℕ) : G.obj (kzObj F p) ≅ kzObj (F ⋙ G) p where
  hom := biproduct.lift fun S => G.map (biproduct.π (fun S : {S : Finset ι // S.card = p} =>
      F.obj (OrderDual.toDual S.1)) S)
  inv := biproduct.desc fun S => G.map (biproduct.ι (fun S : {S : Finset ι // S.card = p} =>
      F.obj (OrderDual.toDual S.1)) S)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have h := congrArg G.map (biproduct.total (f := fun S : {S : Finset ι // S.card = p} =>
      F.obj (OrderDual.toDual S.1)))
    rw [Functor.map_sum, G.map_id] at h
    simpa only [Functor.map_comp] using h
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun S => biproduct.hom_ext _ _ fun S' => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    rw [← G.map_comp, biproduct.ι_π]
    split_ifs with h
    · subst h; simp
    · simp [biproduct.ι_π, h]

private theorem kzD_map (p : ℕ) :
    kzD (F ⋙ G) p = (kzObjIso G F (p + 1)).inv ≫ G.map (kzD F p) ≫ (kzObjIso G F p).hom := by
  refine biproduct.hom_ext' _ _ fun S => biproduct.hom_ext _ _ fun S' => ?_
  simp only [kzObjIso, kzD, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π,
    biproduct.ι_desc, ← G.map_comp_assoc, ← G.map_comp, biproduct.lift_π]
  exact dEnt_map G F _ _

private theorem kzD_map' (p : ℕ) :
    G.map (kzD F p) = (kzObjIso G F (p + 1)).hom ≫ kzD (F ⋙ G) p ≫ (kzObjIso G F p).inv := by
  rw [kzD_map G F p]; simp

variable (j : ι)
  (hiso : ∀ S : Finset ι, j ∉ S →
    IsIso (G.map (F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S))))))

private noncomputable def invInsert (S : Finset ι) :
    (F ⋙ G).obj (OrderDual.toDual S) ⟶ (F ⋙ G).obj (OrderDual.toDual (insert j S)) :=
  if h : j ∉ S then
    @inv _ _ _ _
      (G.map (F.map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S)))))
      (hiso S h)
  else 0

include hiso in
private theorem invInsert_comp (S : Finset ι) (hS : j ∉ S) :
    invInsert G F j hiso S ≫ (F ⋙ G).map (homOfLE (OrderDual.toDual_le_toDual.2
      (Finset.subset_insert j S))) = 𝟙 _ := by
  haveI := hiso S hS
  simp only [invInsert, dif_pos hS]
  exact IsIso.inv_hom_id _

include hiso in
private theorem comp_invInsert (S : Finset ι) (hS : j ∉ S) :
    (F ⋙ G).map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S))) ≫
      invInsert G F j hiso S = 𝟙 _ := by
  haveI := hiso S hS
  simp only [invInsert, dif_pos hS]
  exact IsIso.hom_inv_id (G.map (F.map (homOfLE (OrderDual.toDual_le_toDual.2
    (Finset.subset_insert j S)))))

include hiso in
private theorem exists_homotopy_succ (q : ℕ) :
    ∃ (h₁ : G.obj (kzObj F (q + 1)) ⟶ G.obj (kzObj F (q + 1 + 1)))
      (h₂ : G.obj (kzObj F q) ⟶ G.obj (kzObj F (q + 1))),
      h₁ ≫ G.map (kzD F (q + 1)) + G.map (kzD F q) ≫ h₂ = 𝟙 _ := by
  refine ⟨(kzObjIso G F (q + 1)).hom ≫ kzH (F ⋙ G) j (invInsert G F j hiso) (q + 1) ≫
      (kzObjIso G F (q + 1 + 1)).inv,
    (kzObjIso G F q).hom ≫ kzH (F ⋙ G) j (invInsert G F j hiso) q ≫
      (kzObjIso G F (q + 1)).inv, ?_⟩
  have := homotopy_succ (F ⋙ G) j (invInsert G F j hiso) (invInsert_comp G F j hiso)
    (comp_invInsert G F j hiso) q
  rw [kzD_map' G F, kzD_map' G F]
  calc _ = (kzObjIso G F (q + 1)).hom ≫
        (kzH (F ⋙ G) j (invInsert G F j hiso) (q + 1) ≫ kzD (F ⋙ G) (q + 1) +
        kzD (F ⋙ G) q ≫ kzH (F ⋙ G) j (invInsert G F j hiso) q) ≫
        (kzObjIso G F (q + 1)).inv := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [this]; simp

include hiso in
private theorem exists_homotopy_zero :
    ∃ h₁ : G.obj (kzObj F 0) ⟶ G.obj (kzObj F 1), h₁ ≫ G.map (kzD F 0) = 𝟙 _ := by
  refine ⟨(kzObjIso G F 0).hom ≫ kzH (F ⋙ G) j (invInsert G F j hiso) 0 ≫
    (kzObjIso G F 1).inv, ?_⟩
  have := homotopy_zero (F ⋙ G) j (invInsert G F j hiso) (invInsert_comp G F j hiso)
  rw [kzD_map' G F]
  calc _ = (kzObjIso G F 0).hom ≫
        (kzH (F ⋙ G) j (invInsert G F j hiso) 0 ≫ kzD (F ⋙ G) 0) ≫ (kzObjIso G F 0).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [this]; simp

end Transport

/-! ### Exactness from a contraction, in modules -/

private theorem moduleCat_exact_of_homotopy {R : Type u} [Ring R] {A B C : ModuleCat.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) (h₁ : B ⟶ A) (h₂ : C ⟶ B)
    (h : h₁ ≫ f + g ≫ h₂ = 𝟙 B) : (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨h₁ x, ?_⟩
  have h' := congrArg (fun φ : B ⟶ B => φ x) h
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at h'
  have hx' : g x = 0 := hx
  rw [hx'] at h'
  simpa using h'

private theorem exact_mk₂_of {C : Type*} [Category C] [HasZeroMorphisms C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) :
    (ComposableArrows.mk₂ f g).Exact :=
  ComposableArrows.exact₂_mk _ w h

private theorem exact_of_eq {C : Type*} [Category C] [HasZeroMorphisms C] {A B D : C}
    {f f' : A ⟶ B} {g g' : B ⟶ D} (hf : f = f') (hg : g = g') (w : f ≫ g = 0)
    (w' : f' ≫ g' = 0) (h : (ShortComplex.mk f' g' w').Exact) :
    (ShortComplex.mk f g w).Exact := by
  subst hf hg; exact h

/-! ### Reflecting exactness on stalks -/

open Stacks.ModuleSkyscraper

private theorem hom_eq_zero_of_forall_stalk {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, (modulesStalkFunctor X x).map f = 0) : f = 0 := by
  have hk : IsIso (kernel.ι f) := by
    apply isIso_of_forall_modulesStalk
    intro x
    haveI := modulesStalkFunctor_preservesFiniteLimits x
    have e : (modulesStalkFunctor X x).map (kernel.ι f) =
        kernelComparison f (modulesStalkFunctor X x) ≫
          kernel.ι ((modulesStalkFunctor X x).map f) :=
      (kernelComparison_comp_ι f (modulesStalkFunctor X x)).symm
    rw [e]
    have : ∀ (g : (modulesStalkFunctor X x).obj M ⟶ (modulesStalkFunctor X x).obj N), g = 0 →
        IsIso (kernel.ι g) := by
      rintro g rfl; infer_instance
    haveI := this _ (h x)
    infer_instance
  rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]

private theorem isZero_of_forall_stalk {X : Scheme.{u}} {M : X.Modules}
    (h : ∀ x : X, IsZero ((modulesStalkFunctor X x).obj M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_eq_zero_of_forall_stalk _ fun x => ?_
  rw [(modulesStalkFunctor X x).map_id]
  exact (h x).eq_of_src _ _

private theorem exact_of_forall_stalk {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (h : ∀ x : X, (S.map (modulesStalkFunctor X x)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply isZero_of_forall_stalk
  intro x
  haveI := modulesStalkFunctor_preservesFiniteLimits x
  haveI := modulesStalkFunctor_preservesColimits x
  have := (ShortComplex.exact_iff_isZero_homology _).1 (h x)
  exact this.of_iso (S.mapHomologyIso (modulesStalkFunctor X x)).symm

private theorem epi_of_forall_stalk {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, Epi ((modulesStalkFunctor X x).map f)) : Epi f := by
  rw [← ShortComplex.exact_iff_epi (ShortComplex.mk f (0 : N ⟶ N) (comp_zero)) rfl]
  apply exact_of_forall_stalk
  intro x
  rw [ShortComplex.exact_iff_epi _ (by simp)]
  exact h x

/-! ### Some `s_j` generates the stalk of `A` -/

private theorem exists_isIso_of_epi_of_isColimit {R : Type u} [CommRing R] [IsLocalRing R]
    {P U C : ModuleCat.{u} R} [Module.Invertible R P] (eU : U ≃ₗ[R] R) {ι : Type u}
    (c : ι → (U ⟶ C)) (hc : IsColimit (Cofan.mk C c)) (φ : C ⟶ P) [Epi φ] :
    ∃ i, IsIso (c i ≫ φ) := by
  classical
  haveI : Module.Free R P := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 ‹Module.Free R P›
  have hgen : ∀ z : C, z ∈ ⨆ i, LinearMap.range (c i).hom := by
    intro z
    let N : Submodule R C := ⨆ i, LinearMap.range (c i).hom
    have h0 : ModuleCat.ofHom N.mkQ = (0 : C ⟶ ModuleCat.of R (C ⧸ N)) := by
      refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
      ext u
      simp only [Cofan.mk_pt, Cofan.mk_ι_app, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero, comp_zero,
        LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_iSup_of_mem i ⟨u, rfl⟩)
    have := congrArg (fun f : C ⟶ ModuleCat.of R (C ⧸ N) => f z) h0
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact (Submodule.Quotient.mk_eq_zero N).1 this
  let a : ι → R := fun i => e (φ.hom (c i |>.hom (eU.symm 1)))
  have ha : ∀ i (u : U), e (φ.hom ((c i).hom u)) = eU u * a i := by
    intro i u
    have hu : u = eU u • eU.symm 1 := by
      apply eU.injective
      simp
    conv_lhs => rw [hu]
    simp only [a, map_smul, smul_eq_mul]
  have hex : ∃ i, IsUnit (a i) := by
    obtain ⟨z, hz⟩ : ∃ z : C, φ.hom z = e.symm 1 :=
      (ModuleCat.epi_iff_surjective φ).1 inferInstance (e.symm 1)
    have h1 : (1 : R) = e (φ.hom z) := by rw [hz]; simp
    obtain ⟨f, hf, hfz⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hgen z)
    by_contra hno
    have hmem : ∀ i, a i ∈ IsLocalRing.maximalIdeal R := fun i =>
      (IsLocalRing.mem_maximalIdeal _).2 (fun h => hno ⟨i, h⟩)
    have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have : (1 : R) = ∑ i ∈ f.support, e (φ.hom (f i)) := by
        rw [h1, ← hfz]; simp only [Finsupp.sum, map_sum]
      rw [this]
      refine Ideal.sum_mem _ fun i _ => ?_
      obtain ⟨u, hu⟩ := hf i
      rw [← hu, ha]
      exact Ideal.mul_mem_left _ _ (hmem i)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hone)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩
  have hfun : ∀ u : U, (c i ≫ φ).hom u = e.symm (eU u * a i) := by
    intro u
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, ← ha]
    rfl
  have : ⇑(ConcreteCategory.hom (c i ≫ φ)) = e.symm ∘ (fun r => r * a i) ∘ eU := funext hfun
  rw [this]
  have hb : Function.Bijective (fun r : R => r * a i) := by
    obtain ⟨w, hw⟩ := hi
    rw [← hw]
    exact Units.mulRight_bijective w
  exact e.symm.bijective.comp (hb.comp eU.bijective)

private theorem invertible_stalk (X : Scheme.{u}) (x : X) (A : X.Modules)
    [IsInvertibleModule X A] :
    Module.Invertible (X.presheaf.stalk x) ((modulesStalkFunctor X x).obj A) := by
  let Φ := modulesStalkFunctor X x
  let i1 : ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj (tensorPowModule X A 1)).obj
      (tensorPowModule X A (-1)) ≅ unitModule X :=
    tensorPowModuleAddIso X A 1 (-1) ≪≫ tensorPowModuleZeroIso X A
  let e : (Φ.obj (tensorPowModule X A 1) ⊗ Φ.obj (tensorPowModule X A (-1)) : ModuleCat _) ≅
      Φ.obj (unitModule X) :=
    (modulesStalkTensorIso x _ _).symm ≪≫ Φ.mapIso i1
  have h1 : Module.Invertible (X.presheaf.stalk x) (Φ.obj (tensorPowModule X A 1)) := by
    have tf := (Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse.{u, u, u}
      (X.presheaf.stalk x) (Φ.obj (tensorPowModule X A 1))).1
    have key : (∃ (N : Type u) (_ : AddCommGroup N) (_ : Module (X.presheaf.stalk x) N),
        Nonempty (TensorProduct (X.presheaf.stalk x) (Φ.obj (tensorPowModule X A 1)) N ≃ₗ[X.presheaf.stalk x]
          X.presheaf.stalk x)) ↔
          Module.Invertible (X.presheaf.stalk x) (Φ.obj (tensorPowModule X A 1)) :=
      tf.out 3 2
    exact key.1 ⟨Φ.obj (tensorPowModule X A (-1)), inferInstance, inferInstance,
      ⟨e.toLinearEquiv.trans (Stacks.Ample.unitStalkEquiv X x)⟩⟩
  exact Module.Invertible.congr (Φ.mapIso (tensorPowModuleOneIso X A)).toLinearEquiv

private theorem exists_isIso_stalk_map (X : Scheme.{u}) (x : X) (A : X.Modules)
    [IsInvertibleModule X A] {ι : Type u} (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)
    [Epi u] :
    ∃ j : ι, IsIso ((modulesStalkFunctor X x).map (SheafOfModules.ιFree j ≫ u)) := by
  haveI := invertible_stalk X x A
  have hcol := modulesStalkFunctor_preservesColimits x
  haveI : (modulesStalkFunctor X x).PreservesEpimorphisms := inferInstance
  haveI : Epi ((modulesStalkFunctor X x).map u) := by
    haveI : Epi (C := X.Modules) u := ‹_›
    exact (modulesStalkFunctor X x).map_epi u
  haveI : PreservesColimit (Discrete.functor fun _ : ι => SheafOfModules.unit X.ringCatSheaf)
      (modulesStalkFunctor X x) := hcol.preservesColimitsOfShape.preservesColimit
  have hc : IsColimit (Cofan.mk
      ((modulesStalkFunctor X x).obj (SheafOfModules.free (R := X.ringCatSheaf) ι))
      (fun i => (modulesStalkFunctor X x).map (SheafOfModules.ιFree i))) :=
    isColimitOfHasCoproductOfPreservesColimit (modulesStalkFunctor X x)
      (fun _ : ι => SheafOfModules.unit X.ringCatSheaf)
  obtain ⟨j, hj⟩ := exists_isIso_of_epi_of_isColimit (Stacks.Ample.unitStalkEquiv X x) _ hc
    ((modulesStalkFunctor X x).map u)
  refine ⟨j, ?_⟩
  have e : (modulesStalkFunctor X x).map (SheafOfModules.ιFree j ≫ u) =
      (modulesStalkFunctor X x).map (SheafOfModules.ιFree j) ≫ (modulesStalkFunctor X x).map u :=
    (modulesStalkFunctor X x).map_comp _ _
  exact cast (congrArg IsIso e.symm) hj

/-! ### The cube defining the Koszul complex -/

private theorem mk₁_map_isIso {C : Type*} [Category C] {P Q : C} (g : P ⟶ Q) (a b : Fin 2)
    (hab : a = b) (φ : a ⟶ b) : IsIso ((ComposableArrows.mk₁ g).map φ) := by
  subst hab
  have : φ = 𝟙 a := Subsingleton.elim _ _
  rw [this, (ComposableArrows.mk₁ g).map_id]
  infer_instance

private theorem mk₁_map_zero_one {C : Type*} [Category C] {D : Type*} [Category D] (Φ : C ⥤ D)
    {P Q : C} (g : P ⟶ Q) (a b : Fin 2) (ha : a = 0) (hb : b = 1) (φ : a ⟶ b)
    (h : IsIso (Φ.map g)) : IsIso (Φ.map ((ComposableArrows.mk₁ g).map φ)) := by
  subst ha hb
  have : (ComposableArrows.mk₁ g).map φ = g := rfl
  rw [this]
  exact h

private theorem isIso_map_comp_of {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} (hf : IsIso (F.map f)) (hg : IsIso (F.map g)) :
    IsIso (F.map (f ≫ g)) := by
  rw [F.map_comp]; infer_instance

section Koszul

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

private noncomputable abbrev tensorM (X : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf

private noncomputable def tcon (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) :
    tensorPowModule X A (-1) ⟶ unitModule X :=
  (tensorPowModuleAddIso X A 0 (-1)).inv ≫
      ((tensorM X).map ((tensorPowModuleZeroIso X A).hom ≫ SheafOfModules.ιFree i ≫ u ≫
        (tensorPowModuleOneIso X A).inv)).app _ ≫
      (tensorPowModuleAddIso X A 1 (-1)).hom ≫ (tensorPowModuleZeroIso X A).hom

private noncomputable def factorFun (i : ι) : (Finset ι)ᵒᵈ ⥤ Fin 2 :=
  Monotone.functor
      (f := fun S : (Finset ι)ᵒᵈ => if i ∈ OrderDual.ofDual S then (0 : Fin 2) else 1)
      (fun a b hab => by
        dsimp only
        have : OrderDual.ofDual b ⊆ OrderDual.ofDual a := hab
        split_ifs <;> first | exact le_rfl | exact absurd (this ‹_›) ‹_› | decide)

private noncomputable def factor (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) : (Finset ι)ᵒᵈ ⥤ X.Modules :=
  factorFun i ⋙ ComposableArrows.mk₁ (tcon A u i)

private noncomputable def cubeList (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (l : List ι) :
    (Finset ι)ᵒᵈ ⥤ X.Modules :=
  l.foldr (fun i acc => (factor A u i).prod' acc ⋙ Functor.uncurry.obj (tensorM X))
      ((Functor.const _).obj (unitModule X))

private noncomputable def cube (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) : (Finset ι)ᵒᵈ ⥤ X.Modules :=
  cubeList A u (Finset.univ.sort (· ≤ ·))

private theorem koszulComplex_d_eq (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (p : ℕ) :
    letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
    (koszulComplex A u).d (p + 1) p = kzD (cube A u) p := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  unfold koszulComplex
  simp only [ChainComplex.of_d]
  rfl

private theorem isIso_stalk_tensor_left (x : X) {M M' : X.Modules} (f : M ⟶ M') (N : X.Modules)
    (hf : IsIso ((modulesStalkFunctor X x).map f)) :
    IsIso ((modulesStalkFunctor X x).map (((tensorM X).map f).app N)) := by
  haveI : IsIso ((((curriedTensor (ModuleCat (X.presheaf.stalk x))).map
      ((modulesStalkFunctor X x).map f)).app ((modulesStalkFunctor X x).obj N))) := by
    haveI : IsIso ((curriedTensor (ModuleCat (X.presheaf.stalk x))).map
      ((modulesStalkFunctor X x).map f)) := inferInstance
    infer_instance
  have h := modulesStalkTensorIso_naturality_left x f N
  haveI : IsIso ((modulesStalkFunctor X x).map (((tensorM X).map f).app N) ≫
      (modulesStalkTensorIso x M' N).hom) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (modulesStalkTensorIso x M' N).hom

private theorem isIso_stalk_tensor_right (x : X) (M : X.Modules) {N N' : X.Modules} (g : N ⟶ N')
    (hg : IsIso ((modulesStalkFunctor X x).map g)) :
    IsIso ((modulesStalkFunctor X x).map (((tensorM X).obj M).map g)) := by
  haveI : IsIso ((((curriedTensor (ModuleCat (X.presheaf.stalk x))).obj
      ((modulesStalkFunctor X x).obj M)).map ((modulesStalkFunctor X x).map g))) := inferInstance
  have h := modulesStalkTensorIso_naturality_right x M g
  haveI : IsIso ((modulesStalkFunctor X x).map (((tensorM X).obj M).map g) ≫
      (modulesStalkTensorIso x M N').hom) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (modulesStalkTensorIso x M N').hom

private abbrev insHom (j : ι) (S : Finset ι) :
    OrderDual.toDual (insert j S) ⟶ OrderDual.toDual S :=
  homOfLE (OrderDual.toDual_le_toDual.2 (Finset.subset_insert j S))

variable (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

private theorem factor_isIso_of_ne (i j : ι) (S : Finset ι) (hij : i ≠ j) :
    IsIso ((factor A u i).map (insHom j S)) := by
  show IsIso ((ComposableArrows.mk₁ (tcon A u i)).map ((factorFun i).map (insHom j S)))
  refine mk₁_map_isIso (tcon A u i) _ _ ?_ _
  show (if i ∈ insert j S then (0 : Fin 2) else 1) = if i ∈ S then 0 else 1
  simp [Finset.mem_insert, hij]

private theorem factor_isIso_of_eq (x : X) (j : ι) (S : Finset ι) (hj : j ∉ S)
    (h : IsIso ((modulesStalkFunctor X x).map (tcon A u j))) :
    IsIso ((modulesStalkFunctor X x).map ((factor A u j).map (insHom j S))) := by
  show IsIso ((modulesStalkFunctor X x).map
    ((ComposableArrows.mk₁ (tcon A u j)).map ((factorFun j).map (insHom j S))))
  refine mk₁_map_zero_one (modulesStalkFunctor X x) (tcon A u j) _ _ ?_ ?_ _ h
  · show (if j ∈ insert j S then (0 : Fin 2) else 1) = 0
    simp
  · show (if j ∈ S then (0 : Fin 2) else 1) = 1
    simp [hj]

private theorem tensorM_map_app_isIso {M M' : X.Modules} (f : M ⟶ M') (hf : IsIso f)
    (N : X.Modules) : IsIso (((tensorM X).map f).app N) := by
  haveI : IsIso (C := SheafOfModules.{u} X.ringCatSheaf) f := hf
  haveI : IsIso ((tensorM X).map f) := Functor.map_isIso _ f
  exact NatIso.isIso_app_of_isIso _ _

private theorem tensorM_obj_map_isIso (M : X.Modules) {N N' : X.Modules} (g : N ⟶ N')
    (hg : IsIso g) : IsIso (((tensorM X).obj M).map g) := by
  haveI : IsIso (C := SheafOfModules.{u} X.ringCatSheaf) g := hg
  exact Functor.map_isIso _ g

private theorem stalk_tensorM_map_app_isIso (x : X) {M M' : X.Modules} (f : M ⟶ M')
    (hf : IsIso f) (N : X.Modules) :
    IsIso ((modulesStalkFunctor X x).map (((tensorM X).map f).app N)) := by
  haveI h1 : IsIso (C := X.Modules) (((tensorM X).map f).app N) := tensorM_map_app_isIso f hf N
  exact Functor.map_isIso _ _

private theorem stalk_tensorM_obj_map_isIso (x : X) (M : X.Modules) {N N' : X.Modules}
    (g : N ⟶ N') (hg : IsIso g) :
    IsIso ((modulesStalkFunctor X x).map (((tensorM X).obj M).map g)) := by
  haveI h1 : IsIso (C := X.Modules) (((tensorM X).obj M).map g) := tensorM_obj_map_isIso M g hg
  exact Functor.map_isIso _ _

private theorem cubeList_isIso_of_notMem (j : ι) (S : Finset ι) (l : List ι) (hl : j ∉ l) :
    IsIso ((cubeList A u l).map (insHom j S)) := by
  induction l with
  | nil => exact (inferInstance : IsIso (𝟙 (unitModule X)))
  | cons i l ih =>
    have hij : i ≠ j := fun h => hl (by simp [h])
    have hjl : j ∉ l := fun h => hl (by simp [h])
    show IsIso (((tensorM X).map ((factor A u i).map (insHom j S))).app _ ≫
      ((tensorM X).obj _).map ((cubeList A u l).map (insHom j S)))
    haveI := tensorM_map_app_isIso ((factor A u i).map (insHom j S))
      (factor_isIso_of_ne A u i j S hij) ((cubeList A u l).obj (OrderDual.toDual (insert j S)))
    haveI := tensorM_obj_map_isIso ((factor A u i).obj (OrderDual.toDual S))
      ((cubeList A u l).map (insHom j S)) (ih hjl)
    infer_instance

private theorem stalk_cubeList_isIso (x : X) (j : ι) (S : Finset ι) (hj : j ∉ S)
    (h : IsIso ((modulesStalkFunctor X x).map (tcon A u j))) (l : List ι) (hl : l.Nodup) :
    IsIso ((modulesStalkFunctor X x).map ((cubeList A u l).map (insHom j S))) := by
  induction l with
  | nil =>
    show IsIso ((modulesStalkFunctor X x).map (𝟙 (unitModule X)))
    infer_instance
  | cons i l ih =>
    have hil : i ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    show IsIso ((modulesStalkFunctor X x).map
      (((tensorM X).map ((factor A u i).map (insHom j S))).app _ ≫
      ((tensorM X).obj _).map ((cubeList A u l).map (insHom j S))))
    refine isIso_map_comp_of _ ?_ ?_
    · by_cases hij : i = j
      · subst hij
        exact isIso_stalk_tensor_left x ((factor A u i).map (insHom i S)) _
          (factor_isIso_of_eq A u x i S hj h)
      · exact stalk_tensorM_map_app_isIso x ((factor A u i).map (insHom j S))
          (factor_isIso_of_ne A u i j S hij) ((cubeList A u l).obj (OrderDual.toDual (insert j S)))
    · by_cases hij : i = j
      · subst hij
        exact stalk_tensorM_obj_map_isIso x ((factor A u i).obj (OrderDual.toDual S))
          ((cubeList A u l).map (insHom i S)) (cubeList_isIso_of_notMem A u i S l hil)
      · exact isIso_stalk_tensor_right x _ ((cubeList A u l).map (insHom j S)) (ih hl')

private theorem isIso_stalk_tcon (x : X) (j : ι)
    (h : IsIso ((modulesStalkFunctor X x).map (SheafOfModules.ιFree j ≫ u))) :
    IsIso ((modulesStalkFunctor X x).map (tcon A u j)) := by
  have hs : IsIso ((modulesStalkFunctor X x).map ((tensorPowModuleZeroIso X A).hom ≫
      SheafOfModules.ιFree j ≫ u ≫ (tensorPowModuleOneIso X A).inv)) := by
    have e : (tensorPowModuleZeroIso X A).hom ≫ SheafOfModules.ιFree j ≫ u ≫
        (tensorPowModuleOneIso X A).inv = (tensorPowModuleZeroIso X A).hom ≫
        ((SheafOfModules.ιFree j ≫ u) ≫ (tensorPowModuleOneIso X A).inv) :=
      congrArg (fun m => (tensorPowModuleZeroIso X A).hom ≫ m) (Category.assoc _ _ _).symm
    rw [e]
    exact isIso_map_comp_of _ inferInstance (isIso_map_comp_of _ h inferInstance)
  have i1 : IsIso ((modulesStalkFunctor X x).map (tensorPowModuleAddIso X A 0 (-1)).inv) :=
    inferInstanceAs (IsIso ((modulesStalkFunctor X x).mapIso (tensorPowModuleAddIso X A 0 (-1))).inv)
  have i2 : IsIso ((modulesStalkFunctor X x).map (tensorPowModuleAddIso X A 1 (-1)).hom) :=
    inferInstanceAs (IsIso ((modulesStalkFunctor X x).mapIso (tensorPowModuleAddIso X A 1 (-1))).hom)
  unfold tcon
  exact isIso_map_comp_of _ i1 (isIso_map_comp_of _ (isIso_stalk_tensor_left x _ _ hs)
    (isIso_map_comp_of _ i2 inferInstance))

end Koszul

/-! ### Additivity of the stalk of `- ⊗ 𝓕` -/

section Additive

variable (X : Scheme.{u}) (x : X) (𝓕 : X.Modules)

private noncomputable abbrev tensorRightF : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).flip.obj 𝓕

private noncomputable def stalkTensorIso :
    tensorRightF X 𝓕 ⋙ modulesStalkFunctor X x ≅
      modulesStalkFunctor X x ⋙
        (curriedTensor (ModuleCat (X.presheaf.stalk x))).flip.obj
          ((modulesStalkFunctor X x).obj 𝓕) :=
  NatIso.ofComponents (fun M => modulesStalkTensorIso x M 𝓕) (fun {M M'} φ =>
    modulesStalkTensorIso_naturality_left x φ 𝓕)

private theorem additive_stalk_tensorRight :
    (tensorRightF X 𝓕 ⋙ modulesStalkFunctor X x).Additive := by
  have h1 := modulesStalkFunctor_additive x
  have h2 : ((curriedTensor (ModuleCat (X.presheaf.stalk x))).flip.obj
      ((modulesStalkFunctor X x).obj 𝓕)).Additive := inferInstance
  have h3 : (modulesStalkFunctor X x ⋙ (curriedTensor (ModuleCat (X.presheaf.stalk x))).flip.obj
      ((modulesStalkFunctor X x).obj 𝓕)).Additive :=
    Functor.instAdditiveComp (modulesStalkFunctor X x) _
  exact @Functor.additive_of_iso _ _ _ _ _ _ _ h3 _ (stalkTensorIso X x 𝓕).symm

private theorem isIso_stalk_tensorRightF {M M' : X.Modules} (f : M ⟶ M')
    (hf : IsIso ((modulesStalkFunctor X x).map f)) :
    IsIso ((tensorRightF X 𝓕 ⋙ modulesStalkFunctor X x).map f) :=
  isIso_stalk_tensor_left x f 𝓕 hf

end Additive

section Assembly

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] (A : X.Modules)
  [IsInvertibleModule X A] (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

private theorem exists_isIso_stalk_cube [Epi u] (𝓕 : X.Modules) (x : X) :
    ∃ j : ι, ∀ S : Finset ι, j ∉ S →
      IsIso ((tensorRightF X 𝓕 ⋙ modulesStalkFunctor X x).map ((cube A u).map (insHom j S))) := by
  obtain ⟨j, hj⟩ := exists_isIso_stalk_map X x A u
  refine ⟨j, fun S hS => ?_⟩
  have h1 := isIso_stalk_tcon A u x j hj
  have h2 := stalk_cubeList_isIso A u x j S hS h1 _
    (Finset.sort_nodup (Finset.univ : Finset ι) (· ≤ ·))
  exact isIso_stalk_tensorRightF X x 𝓕 _ h2

private theorem tensor_exact_mk₂ [HasFiniteBiproducts X.Modules] (T : X.Modules ⥤ X.Modules)
    (hadd : ∀ x : X, (T ⋙ modulesStalkFunctor X x).Additive)
    (hiso : ∀ x : X, ∃ j : ι, ∀ S : Finset ι, j ∉ S →
      IsIso ((T ⋙ modulesStalkFunctor X x).map ((cube A u).map (insHom j S)))) (p : ℕ) :
    (ComposableArrows.mk₂ (T.map ((koszulComplex A u).d (p + 2) (p + 1)))
      (T.map ((koszulComplex A u).d (p + 1) p))).Exact := by
  have hw : T.map ((koszulComplex A u).d (p + 2) (p + 1)) ≫
      T.map ((koszulComplex A u).d (p + 1) p) = 0 := by
    refine hom_eq_zero_of_forall_stalk _ fun x => ?_
    haveI := hadd x
    calc (modulesStalkFunctor X x).map
          (T.map ((koszulComplex A u).d (p + 2) (p + 1)) ≫
            T.map ((koszulComplex A u).d (p + 1) p))
        = (T ⋙ modulesStalkFunctor X x).map
          ((koszulComplex A u).d (p + 2) (p + 1) ≫ (koszulComplex A u).d (p + 1) p) := by
          simp only [Functor.comp_map, Functor.map_comp]
      _ = 0 := by
          rw [HomologicalComplex.d_comp_d]
          exact Functor.map_zero _ _ _
  refine exact_mk₂_of _ _ hw (exact_of_forall_stalk _ (fun x => ?_))
  obtain ⟨j, hj⟩ := hiso x
  haveI := hadd x
  obtain ⟨h₁, h₂, h⟩ := exists_homotopy_succ (T ⋙ modulesStalkFunctor X x) (cube A u) j hj p
  have e2 : (koszulComplex A u).d (p + 1 + 1) (p + 1) = kzD (cube A u) (p + 1) :=
    koszulComplex_d_eq A u (p + 1)
  have e1 : (koszulComplex A u).d (p + 1) p = kzD (cube A u) p := koszulComplex_d_eq A u p
  have w' : (T ⋙ modulesStalkFunctor X x).map (kzD (cube A u) (p + 1)) ≫
      (T ⋙ modulesStalkFunctor X x).map (kzD (cube A u) p) = 0 := by
    have hzero : kzD (cube A u) (p + 1) ≫ kzD (cube A u) p = 0 := by
      rw [← e2, ← e1]
      exact HomologicalComplex.d_comp_d _ _ _ _
    rw [← Functor.map_comp, hzero]
    exact Functor.map_zero _ _ _
  show (ShortComplex.mk ((modulesStalkFunctor X x).map
    (T.map ((koszulComplex A u).d (p + 2) (p + 1))))
    ((modulesStalkFunctor X x).map (T.map ((koszulComplex A u).d (p + 1) p))) _).Exact
  refine exact_of_eq (f' := (T ⋙ modulesStalkFunctor X x).map (kzD (cube A u) (p + 1)))
    (g' := (T ⋙ modulesStalkFunctor X x).map (kzD (cube A u) p)) ?_ ?_ _ w'
    (moduleCat_exact_of_homotopy _ _ w' h₁ h₂ h)
  · rw [e2]; rfl
  · rw [e1]; rfl

private theorem tensor_epi [HasFiniteBiproducts X.Modules] (T : X.Modules ⥤ X.Modules)
    (hadd : ∀ x : X, (T ⋙ modulesStalkFunctor X x).Additive)
    (hiso : ∀ x : X, ∃ j : ι, ∀ S : Finset ι, j ∉ S →
      IsIso ((T ⋙ modulesStalkFunctor X x).map ((cube A u).map (insHom j S)))) :
    Epi (T.map ((koszulComplex A u).d 1 0)) := by
  refine epi_of_forall_stalk _ fun x => ?_
  obtain ⟨j, hj⟩ := hiso x
  haveI := hadd x
  obtain ⟨h₁, h⟩ := exists_homotopy_zero (T ⋙ modulesStalkFunctor X x) (cube A u) j hj
  have e0 : (koszulComplex A u).d (0 + 1) 0 = kzD (cube A u) 0 := koszulComplex_d_eq A u 0
  rw [e0]
  exact (IsSplitEpi.mk' ⟨h₁, h⟩).epi

end Assembly

end KoszulExactAux

/-- **Exactness of the Koszul complex of a surjection** ([Lazarsfeld, proof of Theorem 1.8.3]).
If `u : 𝒪_X^{⊕ι} ⟶ A` is surjective, then for every `𝒪_X`-module `𝓕` the complex
`0 → K_N(u) ⊗ 𝓕 → ⋯ → K_1(u) ⊗ 𝓕 → K_0(u) ⊗ 𝓕 → 0` is exact: each pair of consecutive
maps `K_{p+2}(u) ⊗ 𝓕 ⟶ K_{p+1}(u) ⊗ 𝓕 ⟶ K_p(u) ⊗ 𝓕` is exact, and
`K_1(u) ⊗ 𝓕 ⟶ K_0(u) ⊗ 𝓕` is an epimorphism. -/
@[mmp "lem_wpos_koszul_exact"]
public theorem koszulComplex_tensor_exact {X : Scheme.{u}} {ι : Type u} [Fintype ι]
    [LinearOrder ι] (A : X.Modules) [IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) [Epi u] (𝓕 : X.Modules) :
    let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor
      (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).flip.obj 𝓕
    (∀ p : ℕ, (ComposableArrows.mk₂ (T.map ((koszulComplex A u).d (p + 2) (p + 1)))
      (T.map ((koszulComplex A u).d (p + 1) p))).Exact) ∧
    Epi (T.map ((koszulComplex A u).d 1 0)) := by
  intro T
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  have hadd : ∀ x : X, (T ⋙ Stacks.ModuleSkyscraper.modulesStalkFunctor X x).Additive :=
    fun x => KoszulExactAux.additive_stalk_tensorRight X x 𝓕
  have hiso := KoszulExactAux.exists_isIso_stalk_cube A u 𝓕
  exact ⟨KoszulExactAux.tensor_exact_mk₂ A u T hadd hiso, KoszulExactAux.tensor_epi A u T hadd hiso⟩

end MMP.Positivity
