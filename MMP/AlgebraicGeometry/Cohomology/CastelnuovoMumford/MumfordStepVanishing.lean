module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.SpreadingOut.CoefficientModelsModules
public import MMP.AlgebraicGeometry.Positivity.SemiampleBaseTwist
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulComplex
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulExact
public import MMP.Algebra.Homology.FiniteResolutionDerivedVanishing

/-!
# Mumford's regularity theorem: vanishing of higher direct images

Let `f : X ⟶ Y` be a morphism of schemes, `A` an invertible `𝒪_X`-module and `u : 𝒪_X^{⊕ ι} ⟶ A` an
epimorphism from a free module of finite rank. Let `F` be an `𝒪_X`-module and `m` an integer such
that `R^i f_* (F ⊗ A^{m - i}) = 0` for every `i > 0`. Then `R^i f_* (F ⊗ A^{m + 1 - i}) = 0` for
every `i > 0`.

Tensoring the Koszul complex `koszulComplex A u` with `F ⊗ A^{m + 1 - i}` gives an exact sequence
whose degree-`0` term is `F ⊗ A^{m + 1 - i}` and whose degree-`p` term, for `p ≥ 1`, is a finite
direct sum of copies of `F ⊗ A^{m - (i + p - 1)}`, on which `R^{i + p - 1} f_*` vanishes since
`i + p - 1 > 0`. Dimension shifting along the exact sequence
`koszulComplex A u ⊗ (F ⊗ A^{m + 1 - i})` gives `R^i f_* (F ⊗ A^{m + 1 - i}) = 0`.

## Main results

* `Positivity.isZero_rightDerived_pushforward_tensorObj_tensorPowModule_add_one_sub`:
  if `R^i f_* (F ⊗ A^{m - i}) = 0` for every `i > 0`, then `R^i f_* (F ⊗ A^{m + 1 - i}) = 0` for
  every `i > 0`.

## Implementation notes

Lazarsfeld [lazarsfeld2004] works over `ℂ` with a finite-dimensional `ℂ`-vector space `W` and a
surjection `W ⊗_ℂ 𝒪_X → A`. A basis of `W` indexed by a finite type `ι` identifies `W ⊗_ℂ 𝒪_X`
with the free module `SheafOfModules.free ι`, so `W ⊗_ℂ 𝒪_X → A` becomes an epimorphism
`SheafOfModules.free ι ⟶ A`; the field `ℂ` plays no role and no structure morphism to `Spec ℂ` is
assumed. The higher direct images `R^i f_*` are the right derived functors of
`Scheme.Modules.pushforward f`, tensor products are `Scheme.Modules.tensorObj`, and integer tensor
powers of `A` are `Stacks.Ample.tensorPowModule`.

The `p`-th term of the Koszul complex `koszulComplex A u` is a finite direct sum, over the
`p`-element subsets `S ⊆ ι`, of the tensor product over `i ∈ ι` of `A^{⊗(-1)}` for `i ∈ S` and
`𝒪_X` for `i ∉ S`. The summand indexed by `S` is isomorphic to `A^{⊗(-p)}`. For every integer `n`,
the tensor product of `A^{⊗(-p)}` with `F ⊗ A^{⊗n}` is isomorphic to `F ⊗ A^{⊗(n - p)}` by
associativity and commutativity of the tensor product. Each functor `R^q f_*` is additive and so
commutes with finite direct sums. The Koszul complex `koszulComplex A u` vanishes in degree
`#ι + 1`, so dimension shifting takes `#ι + 1` steps.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*, proof of Theorem 1.8.5][lazarsfeld2004]
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace MMP.Positivity

namespace MumfordStepAux

open Stacks.RelativeVeryAmple

/-! ### The cube of the Koszul complex -/

section Cube

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

private noncomputable abbrev tensorM (X : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf

private noncomputable def tcon (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) :
    Stacks.Ample.tensorPowModule X A (-1) ⟶ Stacks.Ample.unitModule X :=
  (Stacks.Ample.tensorPowModuleAddIso X A 0 (-1)).inv ≫
      ((tensorM X).map ((Stacks.Ample.tensorPowModuleZeroIso X A).hom ≫
        SheafOfModules.ιFree i ≫ u ≫ (Stacks.Ample.tensorPowModuleOneIso X A).inv)).app _ ≫
      (Stacks.Ample.tensorPowModuleAddIso X A 1 (-1)).hom ≫
        (Stacks.Ample.tensorPowModuleZeroIso X A).hom

private noncomputable def factorFun (i : ι) : (Finset ι)ᵒᵈ ⥤ Fin 2 :=
  Monotone.functor
      (f := fun S : (Finset ι)ᵒᵈ => if i ∈ OrderDual.ofDual S then (0 : Fin 2) else 1)
      (fun a b hab => by
        dsimp only
        have : OrderDual.ofDual b ⊆ OrderDual.ofDual a := hab
        split_ifs <;> first | exact le_rfl | exact absurd (this ‹_›) ‹_› | decide)

private noncomputable def factor (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (i : ι) :
    (Finset ι)ᵒᵈ ⥤ X.Modules :=
  factorFun i ⋙ ComposableArrows.mk₁ (tcon A u i)

private noncomputable def cubeList (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) (l : List ι) :
    (Finset ι)ᵒᵈ ⥤ X.Modules :=
  l.foldr (fun i acc => (factor A u i).prod' acc ⋙ Functor.uncurry.obj (tensorM X))
      ((Functor.const _).obj (Stacks.Ample.unitModule X))

private noncomputable def cube (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) : (Finset ι)ᵒᵈ ⥤ X.Modules :=
  cubeList A u (Finset.univ.sort (· ≤ ·))

variable (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

private theorem factor_obj_of_mem (i : ι) (S : Finset ι) (h : i ∈ S) :
    (factor A u i).obj (OrderDual.toDual S) = Stacks.Ample.tensorPowModule X A (-1) := by
  have : (factorFun i).obj (OrderDual.toDual S) = 0 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 0
    simp [h]
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  rw [this]; rfl

private theorem factor_obj_of_notMem (i : ι) (S : Finset ι) (h : i ∉ S) :
    (factor A u i).obj (OrderDual.toDual S) = Stacks.Ample.unitModule X := by
  have : (factorFun i).obj (OrderDual.toDual S) = 1 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 1
    simp [h]
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  rw [this]; rfl

private theorem cubeList_iso (l : List ι) (S : Finset ι) (k : ℤ)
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

private theorem cube_iso (S : Finset ι) :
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

private theorem nonempty_tensor_comm_assoc (L F B : X.Modules) :
    Nonempty (tensorModules X L (tensorModules X F B) ≅ tensorModules X F (tensorModules X L B)) :=
  ⟨(Stacks.TensorSheafSpellingIso.tensorModulesAssociator X L F B).symm ≪≫
    tensorModulesMapIso X
      (((Stacks.SheafOfModules.Tensor.sheafTensorBraiding
        (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).app L).app F)
      (Iso.refl B) ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesAssociator X F L B⟩

private theorem nonempty_tensor_pow (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (F : X.Modules) (Q : X.Modules) (k n : ℤ) (e : Q ≅ Stacks.Ample.tensorPowModule X A k) :
    Nonempty (tensorModules X Q (tensorModules X F (Stacks.Ample.tensorPowModule X A n)) ≅
      tensorModules X F (Stacks.Ample.tensorPowModule X A (k + n))) := by
  obtain ⟨c⟩ := nonempty_tensor_comm_assoc (Stacks.Ample.tensorPowModule X A k) F
    (Stacks.Ample.tensorPowModule X A n)
  exact ⟨tensorModulesMapIso X e (Iso.refl _) ≪≫ c ≪≫
    tensorModulesMapIso X (Iso.refl F) (Stacks.Ample.tensorPowModuleAddIso X A k n)⟩

private theorem isZero_obj_biproduct_iff {C D : Type*} [Category C] [Category D] [Preadditive C]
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

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} [Fintype ι] [LinearOrder ι]
  (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
  (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

/-- Tensoring on the right with `P`. -/
private noncomputable abbrev Tf (P : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).flip.obj P

private theorem additive_Tf (P : X.Modules) : (Tf P).Additive := by
  refine @Functor.additive_of_iso _ _ _ _ _ _ _ ?_ _
    ((Stacks.SheafOfModules.Tensor.sheafTensorBraiding
      (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)).app P)
  exact Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat) P

private theorem isZero_per_S (F : X.Modules) (n : ℤ) (q : ℕ) (S : Finset ι) :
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

private theorem koszul_X (p : ℕ) :
    letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
    (koszulComplex A u).X p =
      ⨁ fun S : {S : Finset ι // S.card = p} => (cube A u).obj (OrderDual.toDual S.1) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  unfold koszulComplex
  rfl

private theorem isZero_K_iff (F : X.Modules) (n : ℤ) (q p : ℕ) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((koszulComplex A u).X p))) ↔
    ∀ S : {S : Finset ι // S.card = p}, IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.1.card)))) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasFiniteBiproducts Y.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  haveI := additive_Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))
  rw [koszul_X A u p]
  have := isZero_obj_biproduct_iff
    (Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n)) ⋙
      (Scheme.Modules.pushforward f).rightDerived q)
    (fun S : {S : Finset ι // S.card = p} => (cube A u).obj (OrderDual.toDual S.1))
  exact this.trans (forall_congr' fun S => isZero_per_S f A u F n q S.1)

/-- If `R^q f_*(F ⊗ A^{n - p}) = 0`, then `R^q f_*` vanishes on `K_p(u) ⊗ (F ⊗ A^n)`. -/
private theorem isZero_K_of (F : X.Modules) (n : ℤ) (q p : ℕ)
    (h : IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - p))))) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((koszulComplex A u).X p))) := by
  refine (isZero_K_iff f A u F n q p).2 fun S => ?_
  rw [S.2]
  exact h

/-- The degree-zero term: `R^q f_*` vanishing on `K_0(u) ⊗ (F ⊗ A^n)` gives it on `F ⊗ A^n`. -/
private theorem isZero_of_K_zero (F : X.Modules) (n : ℤ) (q : ℕ)
    (h : IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((koszulComplex A u).X 0)))) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A n))) := by
  have := (isZero_K_iff f A u F n q 0).1 h ⟨∅, rfl⟩
  simpa using this

/-- The terms of the Koszul complex vanish above the rank. -/
private theorem isZero_koszul_X_of_lt (p : ℕ) (hp : Fintype.card ι < p) :
    IsZero ((koszulComplex A u).X p) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  rw [koszul_X A u p]
  haveI : IsEmpty {S : Finset ι // S.card = p} :=
    ⟨fun S => by have := S.2; have := Finset.card_le_univ S.1; omega⟩
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  simp

end Koszul

/-! ### Finite exact sequences from a sequence of morphisms -/

section Chain

variable {C : Type*} [Category C] [HasZeroMorphisms C] (G : ℕ → C) (g : ∀ p, G (p + 1) ⟶ G p)

/-- The morphism `G a ⟶ G b` for `a = b + 1`, namely `g b`. -/
private def gStep : ∀ a b : ℕ, a = b + 1 → (G a ⟶ G b)
  | _, b, rfl => g b

/-- The composable arrows `G L ⟶ G (L - 1) ⟶ ⋯ ⟶ G 0`. -/
private noncomputable def chain (L : ℕ) : ComposableArrows C L :=
  ComposableArrows.mkOfObjOfMapSucc (fun k : Fin (L + 1) => G (L - k.val))
    (fun i => gStep G g (L - (i.castSucc : Fin (L + 1)).val) (L - (i.succ : Fin (L + 1)).val)
      (by have := i.2; simp; omega))

private theorem chain_obj (L : ℕ) (k : Fin (L + 1)) : (chain G g L).obj k = G (L - k.val) :=
  ComposableArrows.mkOfObjOfMapSucc_obj _ _ k

private theorem chain_map (L i : ℕ) (hi : i < L) :
    (chain G g L).map' i (i + 1) (by omega) (by omega) =
      gStep G g (L - i) (L - (i + 1)) (by omega) :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi

private theorem gStep_comp_zero (hw : ∀ p, g (p + 1) ≫ g p = 0) (a b c : ℕ) (h1 : a = b + 1)
    (h2 : b = c + 1) : gStep G g a b h1 ≫ gStep G g b c h2 = 0 := by
  subst h2; subst h1; exact hw c

private theorem gStep_exact (hw : ∀ p, g (p + 1) ≫ g p = 0) (a b c : ℕ) (h1 : a = b + 1)
    (h2 : b = c + 1)
    (hex : (ShortComplex.mk (g (c + 1)) (g c) (hw c)).Exact) :
    (ShortComplex.mk (gStep G g a b h1) (gStep G g b c h2)
      (gStep_comp_zero G g hw a b c h1 h2)).Exact := by
  subst h2; subst h1; exact hex

private theorem gStep_mono (a b : ℕ) (h : a = b + 1) [Mono (g b)] : Mono (gStep G g a b h) := by
  subst h; exact inferInstanceAs (Mono (g b))

private theorem gStep_epi (a b : ℕ) (h : a = b + 1) [Epi (g b)] : Epi (gStep G g a b h) := by
  subst h; exact inferInstanceAs (Epi (g b))

private theorem chain_exact (L : ℕ) (hw : ∀ p, g (p + 1) ≫ g p = 0)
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

/-- Dimension shifting along the exact sequence `0 ⟶ G (N + 1) ⟶ G N ⟶ ⋯ ⟶ G 1 ⟶ G 0 ⟶ 0`. -/
private theorem isZero_rightDerived_of_exact_seq {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C] (Φ : C ⥤ D) [Φ.Additive]
    (G : ℕ → C) (g : ∀ p, G (p + 1) ⟶ G p) (N : ℕ) (hw : ∀ p, g (p + 1) ≫ g p = 0)
    (hex : ∀ p, p + 2 ≤ N + 1 → (ShortComplex.mk (g (p + 1)) (g p) (hw p)).Exact)
    [Mono (g N)] [Epi (g 0)] (j : ℕ)
    (h : ∀ p, p ≤ N → IsZero ((Φ.rightDerived (j + p)).obj (G (p + 1)))) :
    IsZero ((Φ.rightDerived j).obj (G 0)) := by
  have hS := chain_exact G g (N + 1) hw hex
  haveI : Mono ((chain G g (N + 1)).map' 0 1 (by omega) (by omega)) := by
    have e : (chain G g (N + 1)).map' 0 1 (by omega) (by omega) =
        gStep G g (N + 1 - 0) (N + 1 - (0 + 1)) (by omega) := chain_map G g (N + 1) 0 (by omega)
    rw [e]
    haveI : Mono (g (N + 1 - (0 + 1))) := by
      have : N + 1 - (0 + 1) = N := by omega
      rw [this]; infer_instance
    exact gStep_mono G g _ _ _
  haveI : Epi ((chain G g (N + 1)).map' N (N + 1) (by omega) (by omega)) := by
    have e : (chain G g (N + 1)).map' N (N + 1) (by omega) (by omega) =
        gStep G g (N + 1 - N) (N + 1 - (N + 1)) (by omega) :=
      chain_map G g (N + 1) N (by omega)
    rw [e]
    haveI : Epi (g (N + 1 - (N + 1))) := by
      have : N + 1 - (N + 1) = 0 := by omega
      rw [this]; infer_instance
    exact gStep_epi G g _ _ _
  have key := Functor.isZero_rightDerived_obj_of_exact Φ (chain G g (N + 1)) hS j (fun i => by
    have e : (chain G g (N + 1)).obj (Fin.rev i.succ) = G (i.val + 1) := by
      rw [chain_obj]
      congr 1
      have := i.2
      simp [Fin.val_rev]
      omega
    rw [e]
    exact h i.val (by omega))
  have e : (chain G g (N + 1)).obj (Fin.last (N + 1)) = G 0 := by
    rw [chain_obj]; simp
  rw [e] at key
  exact key

end Chain

end MumfordStepAux

/-- **Mumford's regularity theorem, vanishing part.** Let `f : X ⟶ Y` be a morphism of schemes, `A`
an invertible `𝒪_X`-module with an epimorphism `u` onto `A` from a free module of finite rank, `F`
an `𝒪_X`-module and `m : ℤ` with `R^i f_* (F ⊗ A^{m - i}) = 0` for all `i > 0`. Then
`R^i f_* (F ⊗ A^{m + 1 - i}) = 0` for all `i > 0`. -/
@[mmp "lem_wpos_mumford_step_vanishing"]
public theorem isZero_rightDerived_pushforward_tensorObj_tensorPowModule_add_one_sub
    {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} [Finite ι]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) [Epi u]
    (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (Scheme.Modules.tensorObj F (Stacks.Ample.tensorPowModule X A (m - i)))))
    (i : ℕ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (Scheme.Modules.tensorObj F (Stacks.Ample.tensorPowModule X A (m + 1 - i)))) := by
  letI : Fintype ι := Fintype.ofFinite ι
  letI : LinearOrder ι := LinearOrder.lift' (Finite.equivFin ι) (Finite.equivFin ι).injective
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  set n : ℤ := m + 1 - (i : ℤ) with hn
  set P : X.Modules := Scheme.Modules.tensorObj F (Stacks.Ample.tensorPowModule X A n)
    with hP
  haveI := MumfordStepAux.additive_Tf P
  obtain ⟨hex, hepi⟩ := koszulComplex_tensor_exact A u P
  set N := Fintype.card ι with hN
  have hw : ∀ p, (MumfordStepAux.Tf P).map ((koszulComplex A u).d (p + 2) (p + 1)) ≫
      (MumfordStepAux.Tf P).map ((koszulComplex A u).d (p + 1) p) = 0 :=
    fun p => (hex p).toIsComplex.zero 0
  haveI : Mono ((MumfordStepAux.Tf P).map ((koszulComplex A u).d (N + 1) N)) :=
    (((MumfordStepAux.Tf P).map_isZero
      (MumfordStepAux.isZero_koszul_X_of_lt A u (N + 1) (by omega)))).mono _
  haveI : Epi ((MumfordStepAux.Tf P).map ((koszulComplex A u).d (0 + 1) 0)) := hepi
  have key := MumfordStepAux.isZero_rightDerived_of_exact_seq
    (Scheme.Modules.pushforward f)
    (fun p => (MumfordStepAux.Tf P).obj ((koszulComplex A u).X p))
    (fun p => (MumfordStepAux.Tf P).map ((koszulComplex A u).d (p + 1) p)) N
    (fun p => hw p) (fun p hp => (hex p).exact 0) i (fun p hp => by
      have h1 := hF (i + p) (by omega)
      refine MumfordStepAux.isZero_K_of f A u F n (i + p) (p + 1) ?_
      have e : n - ((p + 1 : ℕ) : ℤ) = m - ((i + p : ℕ) : ℤ) := by
        rw [hn]; push_cast; ring
      rw [e]
      exact h1)
  exact MumfordStepAux.isZero_of_K_zero f A u F n i key

end MMP.Positivity
