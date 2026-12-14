module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import MMP.Attr
public import MMP.AlgebraicGeometry.SpreadingOut.CoefficientModelsModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LargeModuleUniverse
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic

/-!
# The Koszul complex of a map to an invertible sheaf

Let `X` be a scheme, `ι` a finite linearly ordered type, `A` an invertible `𝒪_X`-module and
`u : 𝒪_X^{⊕ι} ⟶ A` a homomorphism from the free module with basis `(eᵢ)_{i ∈ ι}`; write
`sᵢ = u(eᵢ) ∈ Γ(X, A)`. The exterior power `Λ^p(𝒪_X^{⊕ι})` is free with basis
`e_S = e_{i₁} ∧ ⋯ ∧ e_{i_p}` indexed by the `p`-element subsets `S = {i₁ < ⋯ < i_p}` of `ι`. The
Koszul complex `K_•(u)` has the term `K_p(u) = Λ^p(𝒪_X^{⊕ι}) ⊗ A^{⊗(-p)}` in degree `p`, a direct
sum of copies of `A^{⊗(-p)}`. For a local section `σ` of `A^{⊗(-p)}`, the differential is
`d(e_S ⊗ σ) = ∑_{t ∈ S} (-1)^{#{i ∈ S | i < t}} e_{S ∖ {t}} ⊗ s_t σ`, where `s_t σ` is the product
in `A ⊗ A^{⊗(-p)} ≅ A^{⊗(1-p)}`.

## Main definitions

* `koszulComplex A u`: the Koszul complex `K_•(u)`, a chain complex of `𝒪_X`-modules indexed by
  `ℕ`.

## Implementation notes

In [lazarsfeld2004] the complex is attached to a finite-dimensional vector space `W` over a field
`k` and a map `W ⊗_k 𝒪_X ⟶ A`. Here `W` is encoded by a basis: `u` is a map from the free module
`SheafOfModules.free ι` on a finite linearly ordered type `ι`, and `Λ^p W ⊗ A^{⊗(-p)}` is the
direct sum over the `p`-element subsets `S ⊆ ι` (the basis `e_S = e_{i₁} ∧ ⋯ ∧ e_{i_p}`,
`i₁ < ⋯ < i_p`). No field `k` is needed.

The summand of `K_p(u)` indexed by `S` is the iterated tensor product
(`Stacks.SheafOfModules.Tensor.sheafTensor`) over `i ∈ ι`, in increasing order, of
`A^{⊗(-1)} = tensorPowModule X A (-1)` for `i ∈ S` and of `𝒪_X` for `i ∉ S`, closed off by
`𝒪_X`; it is isomorphic to `A^{⊗(-p)}`. The component `e_S ⊗ σ ↦ e_{S ∖ {t}} ⊗ s_t σ` of the
differential contracts the `t`-th factor by `A^{⊗(-1)} ⟶ 𝒪_X`, `φ ↦ s_t φ` (the product
`A ⊗ A^{⊗(-1)} ≅ 𝒪_X`), and is the identity on the other factors. These maps assemble into a
functor from the opposite of the poset of subsets of `ι`, so the two ways of contracting two
factors agree, and `d ∘ d = 0` comes down to the cancellation of the signs
`(-1)^{#{i ∈ S | i < t}}`. Equivalently, `K_•(u)` is the tensor product of the two-term
complexes `A^{⊗(-1)} ⟶ 𝒪_X` given by the `sᵢ`.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*][lazarsfeld2004]
* [Stacks Project, Tag 0621](https://stacks.math.columbia.edu/tag/0621)
-/

open CategoryTheory Limits AlgebraicGeometry Stacks.Ample

universe u

namespace MMP.Positivity

/-- If `k ⊆ j` and `j \ k = {a, b}`, then `j = insert a (insert b k)`. -/
public lemma eq_insert_insert_of_sdiff_eq_pair {ι : Type*} [DecidableEq ι] {j k : Finset ι}
    {a b : ι} (hkj : k ⊆ j) (hjk : j \ k = {a, b}) : j = insert a (insert b k) := by
  calc j = k ∪ (j \ k) := (Finset.union_sdiff_of_subset hkj).symm
    _ = _ := by
      rw [hjk]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- A finset between `k` and `insert a (insert b k)` with one more element than `k` is
`insert a k` or `insert b k`. -/
public lemma eq_insert_or_eq_insert_of_card_eq_succ {ι : Type*} [DecidableEq ι] {m k : Finset ι}
    {a b : ι} (hkm : k ⊆ m) (hmj : m ⊆ insert a (insert b k)) (hcard : m.card = k.card + 1) :
    m = insert a k ∨ m = insert b k := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1
    (show (m \ k).card = 1 by rw [Finset.card_sdiff_of_subset hkm]; omega)
  have hxm : x ∈ m \ k := by rw [hx]; exact Finset.mem_singleton_self x
  have hmx : m = insert x k := by
    rw [← Finset.union_sdiff_of_subset hkm, hx, Finset.union_comm, ← Finset.insert_eq]
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hxm
  rcases Finset.mem_insert.1 (hmj hx₁) with h | h
  · exact Or.inl (hmx.trans (by rw [h]))
  · rcases Finset.mem_insert.1 h with h | h
    · exact Or.inr (hmx.trans (by rw [h]))
    · exact absurd h hx₂

/-- The sign cancellation behind `d ∘ d = 0` in the Koszul complex. -/
public lemma sum_sign_mul_sign_eq_zero {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ℕ) :
    ∀ (j : {S : Finset ι // S.card = p + 1 + 1}) (k : {S : Finset ι // S.card = p}),
      k.1 ⊆ j.1 → ∑ m : {S : Finset ι // S.card = p + 1},
        (if k.1 ⊆ m.1 ∧ m.1 ⊆ j.1 then
          (∑ x ∈ j.1 \ m.1, (-1 : ℤ) ^ (m.1.filter (· < x)).card) *
            ∑ x ∈ m.1 \ k.1, (-1 : ℤ) ^ (k.1.filter (· < x)).card
        else 0) = 0 := by
  rintro ⟨j, hj⟩ ⟨k, hk⟩ hkj
  dsimp only at hkj ⊢
  have h2 : (j \ k).card = 2 := by rw [Finset.card_sdiff_of_subset hkj, hj, hk]; omega
  obtain ⟨a, b, hab, hjk⟩ := Finset.card_eq_two.1 h2
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (by rw [hjk, Finset.pair_comm])
      (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have ha : a ∈ j \ k := by rw [hjk]; simp
  have hb : b ∈ j \ k := by rw [hjk]; simp
  rw [Finset.mem_sdiff] at ha hb
  have hj' := eq_insert_insert_of_sdiff_eq_pair hkj hjk
  subst hj'
  have hcard1 : (insert a k).card = p + 1 := by
    rw [Finset.card_insert_of_notMem ha.2, hk]
  have hcard2 : (insert b k).card = p + 1 := by
    rw [Finset.card_insert_of_notMem hb.2, hk]
  rw [Fintype.sum_eq_add ⟨insert a k, hcard1⟩ ⟨insert b k, hcard2⟩]
  · have e1 : insert a (insert b k) \ insert a k = {b} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    have e2 : insert a (insert b k) \ insert b k = {a} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      grind
    have e3 : insert a k \ k = {a} := by
      rw [Finset.insert_sdiff_of_notMem _ ha.2, Finset.sdiff_self, insert_empty_eq]
    have e4 : insert b k \ k = {b} := by
      rw [Finset.insert_sdiff_of_notMem _ hb.2, Finset.sdiff_self, insert_empty_eq]
    have f1 : ((insert a k).filter (· < b)).card = (k.filter (· < b)).card + 1 := by
      rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem (by simp [ha.2])]
    have f2 : ((insert b k).filter (· < a)).card = (k.filter (· < a)).card := by
      rw [Finset.filter_insert, if_neg (not_lt.2 hlt.le)]
    simp only [Finset.subset_insert, true_and, Finset.insert_subset_insert, if_true,
      Finset.insert_subset_iff, Finset.mem_insert, true_or, or_true, and_true, e1, e2, e3,
      e4, Finset.sum_singleton, f1, f2, pow_succ]
    rw [if_pos hkj]
    ring
  · intro h
    have h' := congrArg (fun m : {S : Finset ι // S.card = p + 1} => a ∈ m.1) h
    simp [hab, ha.2] at h'
  · rintro ⟨m, hm⟩ ⟨h1, h2⟩
    rw [if_neg]
    rintro ⟨hkm, hmj⟩
    dsimp only at hkm hmj
    rcases eq_insert_or_eq_insert_of_card_eq_succ hkm hmj (by omega) with h | h
    · exact h1 (Subtype.ext h)
    · exact h2 (Subtype.ext h)

/-- The **Koszul complex** `K_•(u)` of a homomorphism `u : 𝒪_X^{⊕ι} ⟶ A` from a free module of
finite rank to an invertible `𝒪_X`-module `A`. Its term in degree `p` is
`Λ^p(𝒪_X^{⊕ι}) ⊗ A^{⊗(-p)}`, the direct sum over the `p`-element subsets `S ⊆ ι` of copies of
`A^{⊗(-p)}` (zero for `p > #ι`). Writing `e_S` for the exterior product of the basis vectors `eᵢ`,
`i ∈ S`, in increasing order and `sᵢ = u(eᵢ)`, the differential on a local section `e_S ⊗ σ` is
`d(e_S ⊗ σ) = ∑_{t ∈ S} (-1)^{#{i ∈ S | i < t}} e_{S ∖ {t}} ⊗ s_t σ`, where `s_t σ` is the product
in `A ⊗ A^{⊗(-p)} = A^{⊗(1-p)}`. -/
@[expose, mmp "def_wpos_koszul_complex"]
public noncomputable def koszulComplex {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    (A : X.Modules) [IsInvertibleModule X A] (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) :
    ChainComplex X.Modules ℕ :=
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let tensor := Stacks.SheafOfModules.Tensor.sheafTensor
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)
  -- the contraction `A^{⊗(-1)} ⟶ 𝒪_X`, `φ ↦ sᵢ φ`, by the section `sᵢ = u(eᵢ)`
  let t : ι → (tensorPowModule X A (-1) ⟶ unitModule X) := fun i =>
    (tensorPowModuleAddIso X A 0 (-1)).inv ≫
      (tensor.map ((tensorPowModuleZeroIso X A).hom ≫ SheafOfModules.ιFree i ≫ u ≫
        (tensorPowModuleOneIso X A).inv)).app _ ≫
      (tensorPowModuleAddIso X A 1 (-1)).hom ≫ (tensorPowModuleZeroIso X A).hom
  -- the `i`-th factor: `A^{⊗(-1)}` on the subsets containing `i`, `𝒪_X` on the others
  let G : ι → ((Finset ι)ᵒᵈ ⥤ X.Modules) := fun i =>
    Monotone.functor
      (f := fun S : (Finset ι)ᵒᵈ => if i ∈ OrderDual.ofDual S then (0 : Fin 2) else 1)
      (fun a b hab => by
        dsimp only
        have : OrderDual.ofDual b ⊆ OrderDual.ofDual a := hab
        split_ifs <;> first | exact le_rfl | exact absurd (this ‹_›) ‹_› | decide) ⋙
      ComposableArrows.mk₁ (t i)
  -- the cube `S ↦ ⨂ᵢ (G i S)` of tensor products, contravariant in `S`
  let T : (Finset ι)ᵒᵈ ⥤ X.Modules :=
    (Finset.univ.sort (· ≤ ·)).foldr (fun i acc => (G i).prod' acc ⋙ Functor.uncurry.obj tensor)
      ((Functor.const _).obj (unitModule X))
  ChainComplex.of (fun p => ⨁ fun S : {S : Finset ι // S.card = p} => T.obj (OrderDual.toDual S.1))
    (fun p => biproduct.desc fun S => biproduct.lift fun S' =>
      if h : S'.1 ⊆ S.1 then
        (∑ x ∈ S.1 \ S'.1, (-1 : ℤ) ^ (S'.1.filter (· < x)).card) •
          T.map (homOfLE (OrderDual.toDual_le_toDual.2 h))
      else 0)
    (fun p => by
      refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
      simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_desc_assoc,
        Preadditive.sum_comp, biproduct.lift_π, comp_zero, zero_comp]
      by_cases hkj : k.1 ⊆ j.1
      · rw [← zero_smul ℤ (T.map (homOfLE (OrderDual.toDual_le_toDual.2 hkj))),
          ← sum_sign_mul_sign_eq_zero p j k hkj, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h1 : m.1 ⊆ j.1 <;> by_cases h2 : k.1 ⊆ m.1
        · rw [dif_pos h1, dif_pos h2, if_pos ⟨h2, h1⟩, Preadditive.zsmul_comp,
            Preadditive.comp_zsmul, smul_smul, ← T.map_comp]
          rfl
        all_goals simp [h1, h2]
      · refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m.1 ⊆ j.1 <;> by_cases h2 : k.1 ⊆ m.1
        · exact absurd (h2.trans h1) hkj
        all_goals simp [h1, h2])

end MMP.Positivity
