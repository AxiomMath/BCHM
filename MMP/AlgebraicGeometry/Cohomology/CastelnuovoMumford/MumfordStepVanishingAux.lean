module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.SpreadingOut.CoefficientModelsModules
public import MMP.AlgebraicGeometry.Positivity.SemiampleBaseTwist

/-!
Helpers of card `lem_wpos_mumford_step_vanishing`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_wpos_mumford_step_vanishing` is a card.
-/

@[expose] public section

namespace Helpers_lem_wpos_mumford_step_vanishing

universe u

open CategoryTheory Limits AlgebraicGeometry
open Stacks.RelativeVeryAmple






/-! ### The cube of the Koszul complex -/

section Cube

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

noncomputable abbrev tensorM (X : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf

noncomputable def tcon (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) :
    Stacks.Ample.tensorPowModule X A (-1) ⟶ Stacks.Ample.unitModule X :=
  (Stacks.Ample.tensorPowModuleAddIso X A 0 (-1)).inv ≫
      ((tensorM X).map ((Stacks.Ample.tensorPowModuleZeroIso X A).hom ≫
        SheafOfModules.ιFree i ≫ u ≫ (Stacks.Ample.tensorPowModuleOneIso X A).inv)).app _ ≫
      (Stacks.Ample.tensorPowModuleAddIso X A 1 (-1)).hom ≫
        (Stacks.Ample.tensorPowModuleZeroIso X A).hom

noncomputable def factorFun (i : ι) : (Finset ι)ᵒᵈ ⥤ Fin 2 :=
  Monotone.functor
      (f := fun S : (Finset ι)ᵒᵈ => if i ∈ OrderDual.ofDual S then (0 : Fin 2) else 1)
      (fun a b hab => by
        dsimp only
        have : OrderDual.ofDual b ⊆ OrderDual.ofDual a := hab
        split_ifs <;> first | exact le_rfl | exact absurd (this ‹_›) ‹_› | decide)

noncomputable def factor (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) :
    (Finset ι)ᵒᵈ ⥤ X.Modules :=
  factorFun i ⋙ ComposableArrows.mk₁ (tcon A u i)

noncomputable def cubeList (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (l : List ι) :
    (Finset ι)ᵒᵈ ⥤ X.Modules :=
  l.foldr (fun i acc => (factor A u i).prod' acc ⋙ Functor.uncurry.obj (tensorM X))
      ((Functor.const _).obj (Stacks.Ample.unitModule X))

noncomputable def cube (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) : (Finset ι)ᵒᵈ ⥤ X.Modules :=
  cubeList A u (Finset.univ.sort (· ≤ ·))

variable (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

theorem factor_obj_of_mem (i : ι) (S : Finset ι) (h : i ∈ S) :
    (factor A u i).obj (OrderDual.toDual S) = Stacks.Ample.tensorPowModule X A (-1) := by
  have : (factorFun i).obj (OrderDual.toDual S) = 0 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 0
    simp [h]
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  rw [this]; rfl

theorem factor_obj_of_notMem (i : ι) (S : Finset ι) (h : i ∉ S) :
    (factor A u i).obj (OrderDual.toDual S) = Stacks.Ample.unitModule X := by
  have : (factorFun i).obj (OrderDual.toDual S) = 1 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 1
    simp [h]
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  rw [this]; rfl

theorem cubeList_iso (l : List ι) (S : Finset ι) (k : ℤ)
    (hk : k = -((l.countP (fun i => decide (i ∈ S)) : ℕ) : ℤ)) :
    Nonempty ((cubeList A u l).obj (OrderDual.toDual S) ≅ Stacks.Ample.tensorPowModule X A k) := by
  induction l generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨(Stacks.Ample.tensorPowModuleZeroIso X A).symm⟩
  | cons i l ih =>
    by_cases hi : i ∈ S
    · obtain ⟨e⟩ := ih (-((l.countP (fun i => decide (i ∈ S)) : ℕ) : ℤ)) rfl
      have hk' : k = -1 + -((l.countP (fun i => decide (i ∈ S)) : ℕ) : ℤ) := by
        rw [hk, List.countP_cons_of_pos (by simpa using hi)]; push_cast; ring
      subst hk'
      refine ⟨?_⟩
      have h1 : (cubeList A u (i :: l)).obj (OrderDual.toDual S) =
          tensorModules X ((factor A u i).obj (OrderDual.toDual S))
            ((cubeList A u l).obj (OrderDual.toDual S)) := rfl
      refine eqToIso h1 ≪≫ tensorModulesMapIso X (eqToIso (factor_obj_of_mem A u i S hi)) e ≪≫
        Stacks.Ample.tensorPowModuleAddIso X A _ _
    · obtain ⟨e⟩ := ih k (by rw [hk, List.countP_cons_of_neg (by simpa using hi)])
      refine ⟨?_⟩
      have h1 : (cubeList A u (i :: l)).obj (OrderDual.toDual S) =
          tensorModules X ((factor A u i).obj (OrderDual.toDual S))
            ((cubeList A u l).obj (OrderDual.toDual S)) := rfl
      refine eqToIso h1 ≪≫ tensorModulesMapIso X (eqToIso (factor_obj_of_notMem A u i S hi)) e ≪≫
        Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _

theorem cube_iso (S : Finset ι) :
    Nonempty ((cube A u).obj (OrderDual.toDual S) ≅
      Stacks.Ample.tensorPowModule X A (-(S.card : ℤ))) := by
  refine cubeList_iso A u _ S _ ?_
  have : (Finset.univ.sort (· ≤ ·)).countP (fun i => decide (i ∈ S)) = S.card := by
    rw [← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter]
    show (Finset.univ.filter (· ∈ S)).card = S.card
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [this]

end Cube

/-! ### Tensor products with `F ⊗ A^n` and higher direct images -/

section Tensor

variable {X : Scheme.{u}}

theorem nonempty_tensor_comm_assoc (L F B : X.Modules) :
    Nonempty (tensorModules X L (tensorModules X F B) ≅ tensorModules X F (tensorModules X L B)) :=
  ⟨(Stacks.TensorSheafSpellingIso.tensorModulesAssociator X L F B).symm ≪≫
    tensorModulesMapIso X
      (((Stacks.SheafOfModules.Tensor.sheafTensorBraiding
        (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).app L).app F)
      (Iso.refl B) ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesAssociator X F L B⟩

theorem nonempty_tensor_pow (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (F : X.Modules) (Q : X.Modules) (k n : ℤ) (e : Q ≅ Stacks.Ample.tensorPowModule X A k) :
    Nonempty (tensorModules X Q (tensorModules X F (Stacks.Ample.tensorPowModule X A n)) ≅
      tensorModules X F (Stacks.Ample.tensorPowModule X A (k + n))) := by
  obtain ⟨c⟩ := nonempty_tensor_comm_assoc (Stacks.Ample.tensorPowModule X A k) F
    (Stacks.Ample.tensorPowModule X A n)
  exact ⟨tensorModulesMapIso X e (Iso.refl _) ≪≫ c ≪≫
    tensorModulesMapIso X (Iso.refl F) (Stacks.Ample.tensorPowModuleAddIso X A k n)⟩

theorem isZero_obj_biproduct_iff {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D] (H : C ⥤ D) [H.Additive]
    {J : Type*} [Fintype J] (M : J → C) :
    IsZero (H.obj (⨁ M)) ↔ ∀ j, IsZero (H.obj (M j)) := by
  constructor
  · intro h j
    rw [IsZero.iff_id_eq_zero]
    have := congrArg H.map (biproduct.ι_π_self M j)
    rw [H.map_comp, H.map_id] at this
    rw [← this]
    rw [h.eq_of_tgt (H.map (biproduct.ι M j)) 0, zero_comp]
  · intro h
    rw [IsZero.iff_id_eq_zero, ← H.map_id, ← biproduct.total, H.map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [H.map_comp, (h j).eq_of_tgt (H.map (biproduct.π M j)) 0, zero_comp]

end Tensor

/-! ### Higher direct images of the terms of the tensored Koszul complex -/

section Koszul

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} [Fintype ι] [LinearOrder ι] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

/-- Tensoring on the right with `P`. -/
noncomputable abbrev Tf (P : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).flip.obj P

theorem additive_Tf (P : X.Modules) : (Tf P).Additive := by
  refine @Functor.additive_of_iso _ _ _ _ _ _ _ ?_ _
    ((Stacks.SheafOfModules.Tensor.sheafTensorBraiding
      (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).app P)
  exact Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat) P

theorem isZero_per_S (F : X.Modules) (n : ℤ) (q : ℕ) (S : Finset ι) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((cube A u).obj (OrderDual.toDual S)))) ↔
    IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)))) := by
  obtain ⟨e⟩ := cube_iso A u S
  obtain ⟨e'⟩ := nonempty_tensor_pow A F _ _ n e
  have e'' : (Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
      ((cube A u).obj (OrderDual.toDual S)) ≅
      tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)) :=
    e' ≪≫ eqToIso (by rw [show -(S.card : ℤ) + n = n - S.card by ring])
  exact (((Scheme.Modules.pushforward f).rightDerived q).mapIso e'').isZero_iff






end Koszul

/-! ### Finite exact sequences from a sequence of morphisms -/

section Chain

variable {C : Type*} [Category C] [HasZeroMorphisms C] (G : ℕ → C) (g : ∀ p, G (p + 1) ⟶ G p)

/-- The morphism `G a ⟶ G b` for `a = b + 1`, namely `g b`. -/
def gStep : ∀ a b : ℕ, a = b + 1 → (G a ⟶ G b)
  | _, b, rfl => g b

/-- The composable arrows `G L ⟶ G (L - 1) ⟶ ⋯ ⟶ G 0`. -/
noncomputable def chain (L : ℕ) : ComposableArrows C L :=
  ComposableArrows.mkOfObjOfMapSucc (fun k : Fin (L + 1) => G (L - k.val))
    (fun i => gStep G g (L - (i.castSucc : Fin (L + 1)).val) (L - (i.succ : Fin (L + 1)).val)
      (by have := i.2; simp; omega))

theorem chain_obj (L : ℕ) (k : Fin (L + 1)) : (chain G g L).obj k = G (L - k.val) :=
  ComposableArrows.mkOfObjOfMapSucc_obj _ _ k

theorem chain_map (L i : ℕ) (hi : i < L) :
    (chain G g L).map' i (i + 1) (by omega) (by omega) =
      gStep G g (L - i) (L - (i + 1)) (by omega) :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi

theorem gStep_comp_zero (hw : ∀ p, g (p + 1) ≫ g p = 0) (a b c : ℕ) (h1 : a = b + 1)
    (h2 : b = c + 1) : gStep G g a b h1 ≫ gStep G g b c h2 = 0 := by
  subst h2; subst h1; exact hw c

theorem gStep_exact (hw : ∀ p, g (p + 1) ≫ g p = 0) (a b c : ℕ) (h1 : a = b + 1)
    (h2 : b = c + 1)
    (hex : (ShortComplex.mk (g (c + 1)) (g c) (hw c)).Exact) :
    (ShortComplex.mk (gStep G g a b h1) (gStep G g b c h2)
      (gStep_comp_zero G g hw a b c h1 h2)).Exact := by
  subst h2; subst h1; exact hex

theorem gStep_mono (a b : ℕ) (h : a = b + 1) [Mono (g b)] : Mono (gStep G g a b h) := by
  subst h; exact inferInstanceAs (Mono (g b))

theorem gStep_epi (a b : ℕ) (h : a = b + 1) [Epi (g b)] : Epi (gStep G g a b h) := by
  subst h; exact inferInstanceAs (Epi (g b))

theorem chain_exact (L : ℕ) (hw : ∀ p, g (p + 1) ≫ g p = 0)
    (hex : ∀ p, p + 2 ≤ L → (ShortComplex.mk (g (p + 1)) (g p) (hw p)).Exact) :
    (chain G g L).Exact := by
  have hc : (chain G g L).IsComplex := by
    refine ComposableArrows.IsComplex.mk fun i hi => ?_
    have e1 := chain_map G g L i (by omega)
    have e2 := chain_map G g L (i + 1) (by omega)
    exact (congrArg₂ (fun a b => a ≫ b) e1 e2).trans
      (gStep_comp_zero G g hw _ _ _ _ _)
  refine ComposableArrows.Exact.mk hc fun i hi => ?_
  have e1 := chain_map G g L i (by omega)
  have e2 := chain_map G g L (i + 1) (by omega)
  have key := gStep_exact G g hw (L - i) (L - (i + 1)) (L - (i + 1 + 1)) (by omega) (by omega)
    (hex (L - (i + 1 + 1)) (by omega))
  let T' : ShortComplex C := ShortComplex.mk (gStep G g (L - i) (L - (i + 1)) (by omega))
    (gStep G g (L - (i + 1)) (L - (i + 1 + 1)) (by omega))
    (gStep_comp_zero G g hw _ _ _ _ _)
  have iso : (chain G g L).sc hc i hi ≅ T' :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (e1.symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (e2.symm.trans (Category.comp_id _).symm))
  exact (ShortComplex.exact_iff_of_iso iso).2 key


end Chain

end Helpers_lem_wpos_mumford_step_vanishing
