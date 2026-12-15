module
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.AlgebraicGeometry.Toroidal.Torification.IdealInvariantGenerators
public import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion

/-!
# The lifted action preserves the torific boundary

Let the split torus `T = Spec k[M]` (`M` a finitely generated free abelian group) act on a
`k`-scheme `Z`, let `π : Z → Y` be a good quotient (`IsGoodQuotient`), let `l = (l_1, …, l_k)` be a
family of characters with `∑ j, l j = 0`, and let `D_Z` be a `T`-stable closed subscheme of `Z`.
Let `b : Z^tor → Z` be the normalized blow-up of `Z` along the torific ideal `𝓘_l`, and
`D^tor = (b⁻¹(D_Z) ∪ b⁻¹(V(𝓘_l)))_red` the torific boundary (`torificBoundary`). Then every action
of `T` on `Z^tor` for which `b` is equivariant preserves `D^tor` scheme-theoretically:
`act⁻¹(D^tor) = pr⁻¹(D^tor)` as closed subschemes of `T × Z^tor`.

Indeed `D_Z` is `T`-stable by assumption and `V(𝓘_l)` is `T`-stable because `𝓘_l` is generated
by invariants over each `π⁻¹ V`; equivariance of `b` transports this stability to the preimages
in `Z^tor`, and both preimages of the reduced `D^tor` are reduced, `act` and `pr` being smooth.

## Main results

* `IsGoodQuotient.torificBoundary_comap_smul_eq_comap_snd`: for every action of `T` on `Z^tor`
  making `b` equivariant, `act⁻¹(D^tor) = pr⁻¹(D^tor)`.

## Implementation notes

* As in `IsGoodQuotient.existsUnique_torificBlowUp_action`, an action of `T` is a
  `CategoryTheory.ModObj` structure for the monoid object `Spec k[M]` of `Over (Spec k)`,
  equivariance of `b` is `CategoryTheory.IsModHom`, and `Z^tor` is viewed over `Spec k` through
  `b`. Closed subschemes are ideal sheaves, and preimages are
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* Abramovich and Temkin work with a log smooth `B`-scheme `(Z, D_Z, f)` of finite type over `ℂ` and
  an action as in `IsLogAction`. Of this only the stability of the boundary,
  `D_Z.comap act = D_Z.comap pr` (the field `IsLogAction.comap_eq`), is used; normality and
  finiteness of `Z`, the base `B` and the field `ℂ` play no role.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private theorem algebraSmooth_addMonoidAlgebra_aux {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Algebra.Smooth k (AddMonoidAlgebra k M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨hloc, -⟩ :=
    MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
  exact Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) _

private theorem smooth_torus_hom_aux {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Smooth ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom := by
  haveI := algebraSmooth_addMonoidAlgebra_aux (k := k) (M := M)
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-- The torific ideal is the pullback of its pushforward along a good quotient. -/
private theorem torificIdeal_eq_comap_map_aux {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} {ι : Type*} [Fintype ι] {l : ι → M}
    (hπ : IsGoodQuotient M π) (hl : ∑ j, l j = 0) :
    torificIdeal X π l = ((torificIdeal X π l).map π).comap π := by
  haveI : IsAffineHom π := hπ.1
  refine le_antisymm ?_ (Scheme.IdealSheafData.comap_map_le _ _)
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun V : Y.affineOpens => (⟨π ⁻¹ᵁ V.1, V.2.preimage π⟩ : X.left.affineOpens)) ?_ ?_
  · simp only
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
    rfl
  · intro V
    set K := (torificIdeal X π l).map π with hK
    obtain ⟨-, heq⟩ := IsGoodQuotient.torificIdeal_ideal_eq_map hπ hl V.1 V.2
    have hKV : K.ideal V = ((torificIdeal X π l).ideal ⟨π ⁻¹ᵁ V.1, V.2.preimage π⟩).comap
        (π.app V.1).hom := Scheme.IdealSheafData.ideal_map_of_isAffineHom _ _ _
    have hlow : (K.ideal V).map (π.app V.1).hom ≤
        (K.comap π).ideal ⟨π ⁻¹ᵁ V.1, V.2.preimage π⟩ := by
      rw [Ideal.map_le_iff_le_comap]
      have := Scheme.IdealSheafData.ideal_mono (Scheme.IdealSheafData.le_map_comap K π) V
      rwa [Scheme.IdealSheafData.ideal_map_of_isAffineHom (K.comap π) π V] at this
    refine le_trans ?_ hlow
    show (torificIdeal X π l).ideal ⟨π ⁻¹ᵁ V.1, V.2.preimage π⟩ ≤ _
    rw [heq, hKV]
    refine Ideal.map_mono (f := (π.app V.1).hom) ?_
    refine (Ideal.le_comap_map (f := (π.app V.1).hom)).trans (le_of_eq ?_)
    rw [heq]

section Shear

open MonoidalCategory CartesianMonoidalCategory MonObj

attribute [local instance] Hom.group in
/-- The shearing morphism `(g, x) ↦ (g, g • x)` of `G ⊗ X` is an isomorphism for a group object
`G` acting on `X`, with inverse `(g, x) ↦ (g, g⁻¹ • x)`. -/
private theorem isIso_lift_fst_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] :
    IsIso (lift (fst G X) (ModObj.smul (M := G) (X := X))) := by
  have key3 : ∀ {Y Z : C} (f : Z ⟶ Y) (g : Y ⟶ G) (y : Y ⟶ X),
      f ≫ (g • y) = (f ≫ g) • (f ≫ y) := by
    intro Y Z f g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc, comp_lift]
  have hs : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  refine ⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, key3, Category.id_comp, GrpObj.comp_inv, lift_fst, lift_snd,
        hs]
      exact inv_smul_smul _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Hom.smul_def]
      exact smul_inv_smul _ _

private theorem smooth_snd_left_aux {S : Scheme.{u}} (V W : Over S) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (Limits.pullback.snd V.hom W.hom)
  infer_instance

/-- The action morphism `G ⊗ Z ⟶ Z` of a group object with smooth structure morphism is smooth:
it is the projection composed with the shear isomorphism. -/
private theorem smooth_smul_left_aux {S : Scheme.{u}} (G : Over S) [GrpObj G] [Smooth G.hom]
    (Z : Over S) [ModObj G Z] : Smooth (ModObj.smul (M := G) (X := Z)).left := by
  haveI : Smooth (snd G Z).left := smooth_snd_left_aux G Z
  haveI := isIso_lift_fst_smul_aux G Z
  haveI : IsIso (lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left := inferInstance
  have hσpr : (lift (fst G Z) (ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      (ModObj.smul (M := G) (X := Z)).left := by
    have := congrArg Over.Hom.left (lift_snd (fst G Z) (ModObj.smul (M := G) (X := Z)))
    simpa using this
  rw [← hσpr]
  infer_instance

/-- Equivariant morphisms transport stable ideal sheaves to stable ideal sheaves. -/
private theorem comap_smul_eq_of_isModHom_aux {S : Scheme.{u}} (G : Over S) [MonObj G]
    {Z' X : Over S} [ModObj G Z'] [ModObj G X] (b : Z' ⟶ X) [IsModHom G b]
    (J : X.left.IdealSheafData)
    (hJ : J.comap (ModObj.smul (M := G) (X := X)).left = J.comap (snd G X).left) :
    (J.comap b.left).comap (ModObj.smul (M := G) (X := Z')).left =
      (J.comap b.left).comap (snd G Z').left := by
  have e1 : (ModObj.smul (M := G) (X := Z')).left ≫ b.left =
      (G ◁ b).left ≫ (ModObj.smul (M := G) (X := X)).left :=
    congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := b))
  have e2 : (snd G Z').left ≫ b.left = (G ◁ b).left ≫ (snd G X).left :=
    congrArg Over.Hom.left (whiskerLeft_snd G b).symm
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1, e2,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJ]

end Shear

open Limits in
/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is again reduced, that is, equal to its radical. -/
private theorem radical_comap_eq_comap_of_smooth_aux {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [Smooth g] [IsReduced I.subscheme] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem support_inf_aux {X : Scheme.{u}} (P Q : X.IdealSheafData) :
    (P ⊓ Q).support = P.support ⊔ Q.support := by
  refine le_antisymm ?_ (sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
    (Scheme.IdealSheafData.support_antitone inf_le_right))
  rw [← Scheme.IdealSheafData.support_mul]
  refine Scheme.IdealSheafData.support_antitone ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
  exact Ideal.mul_le_inf

private theorem mem_support_comap_aux {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

/-- If two smooth morphisms `f, g` into `V` pull back the support of `A` to the same set, they
pull back the radical of `A` to the same ideal sheaf: both pullbacks are reduced. -/
private theorem comap_radical_eq_of_smooth_aux {W V : Scheme.{u}} (A : V.IdealSheafData)
    (f g : W ⟶ V) [Smooth f] [Smooth g]
    (h : ∀ x : W, f x ∈ A.support ↔ g x ∈ A.support) :
    A.radical.comap f = A.radical.comap g := by
  have h0 : IsReduced (Scheme.IdealSheafData.vanishingIdeal A.support).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at h0
  rw [← radical_comap_eq_comap_of_smooth_aux A.radical f,
    ← radical_comap_eq_comap_of_smooth_aux A.radical g,
    ← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := A.radical.comap g)]
  congr 1
  refine TopologicalSpace.Closeds.ext (Set.ext fun x => ?_)
  have h1 := mem_support_comap_aux A.radical f x
  have h2 := mem_support_comap_aux A.radical g x
  rw [Scheme.IdealSheafData.support_radical] at h1 h2
  exact h1.trans ((h x).trans h2.symm)

/-- **The lifted action preserves the torific boundary.** Let `T = Spec k[M]`, with `M` free
abelian of finite rank, act on a `k`-scheme `X`, let `π : X → Y` be a good quotient, `l` a finite
family of characters with `∑ j, l j = 0`, and `D_Z` a `T`-stable ideal sheaf on `X`. Then for every
action of `T` on the source `Z^tor` of `b = normalizedBlowUp (torificIdeal X π l) hI` for which `b`
is equivariant, the torific boundary `D^tor = torificBoundary X π l hI D_Z` satisfies
`act⁻¹(D^tor) = pr⁻¹(D^tor)`. -/
@[mmp "lem_tzn1_qt_torific_action_boundary"]
public theorem IsGoodQuotient.torificBoundary_comap_smul_eq_comap_snd {k : Type u} [Field k]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : ∑ j, l j = 0)
    (hI : ∀ U : (blowUp (torificIdeal X π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal X π l))) → (irreducibleComponents U).Finite)
    (DZ : X.left.IdealSheafData)
    (hD : DZ.comap
        (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left =
      DZ.comap
        (CartesianMonoidalCategory.snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k))) X).left)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X)] :
    (torificBoundary X π l hI DZ).comap
        (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))).left =
      (torificBoundary X π l hI DZ).comap
        (CartesianMonoidalCategory.snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k))) (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))).left := by
  classical
  haveI : Smooth ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom :=
    smooth_torus_hom_aux
  have hJ : (torificIdeal X π l).comap
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left =
      (torificIdeal X π l).comap
        (CartesianMonoidalCategory.snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k))) X).left := by
    have h := torificIdeal_eq_comap_map_aux hπ hl
    have h1 := congrArg (fun I => I.comap
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left) h
    have h2 := congrArg (fun I => I.comap
      (CartesianMonoidalCategory.snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k))) X).left) h
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hπ.2.1]
  have hP := comap_smul_eq_of_isModHom_aux
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X) DZ hD
  have hQ := comap_smul_eq_of_isModHom_aux
    ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X) _ hJ
  haveI := smooth_smul_left_aux ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))
  haveI := smooth_snd_left_aux ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))
  unfold torificBoundary
  refine comap_radical_eq_of_smooth_aux _ _ _ fun x => ?_
  have hsup : ∀ {W : Scheme.{u}} (S T : TopologicalSpace.Closeds W) (y : W),
      y ∈ S ⊔ T ↔ y ∈ S ∨ y ∈ T := fun S T y => by
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]; rfl
  have hPx := (mem_support_comap_aux _ _ x).symm.trans
    ((Iff.of_eq (congrArg (fun I => x ∈ I.support) hP)).trans (mem_support_comap_aux _ _ x))
  have hQx := (mem_support_comap_aux _ _ x).symm.trans
    ((Iff.of_eq (congrArg (fun I => x ∈ I.support) hQ)).trans (mem_support_comap_aux _ _ x))
  rw [support_inf_aux, hsup, hsup]
  exact or_congr hPx hQx

end MMP

end
