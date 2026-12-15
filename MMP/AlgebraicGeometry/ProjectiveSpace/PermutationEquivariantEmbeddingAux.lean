module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_segre
public import MMP.Helpers.lem_tzn1_lg_equivariant_embedding_segre_permutation

/-!
Helpers of card `lem_tzn1_lg_equivariant_embedding_projective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_lg_equivariant_embedding_projective` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_lg_equivariant_embedding_projective

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Intersection
attribute [local instance] MvPolynomial.gradedAlgebra
open Helpers_lem_tzn1_lg_equivariant_embedding_segre


attribute [local instance] MvPolynomial.gradedAlgebra



section SegreU


variable (k : Type u) [Field k] (S : Type u) [Fintype S] (ι : Type u)

noncomputable abbrev sgP : Scheme.{u} :=
  widePullback (Spec (.of k)) (fun _ : S => ProjSpace k ι) (fun _ => ProjSpace.toSpec k ι)

noncomputable abbrev sgPr (γ : S) : sgP k S ι ⟶ ProjSpace k ι :=
  WidePullback.π (fun _ : S => ProjSpace.toSpec k ι) γ

noncomputable abbrev sgU (I : S → ι) : (sgP k S ι).Opens :=
  ⨅ γ, sgPr k S ι γ ⁻¹ᵁ segreD k ι (I γ)

noncomputable def sgCoord (I K : S → ι) (γ : S) : Γ(sgP k S ι, sgU k S ι I) :=
  (sgPr k S ι γ).appLE (segreD k ι (I γ)) (sgU k S ι I)
    (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ) (segreFrac k ι (I γ) (K γ))

theorem sgCoord_self (I : S → ι) (γ : S) : sgCoord k S ι I I γ = 1 := by
  unfold sgCoord
  rw [segreFrac_self, map_one]

theorem sgW (I I' : S → ι) (γ : S) :
    sgU k S ι I ⊓ sgU k S ι I' ≤ sgPr k S ι γ ⁻¹ᵁ (segreD k ι (I γ) ⊓ segreD k ι (I' γ)) :=
  le_inf (inf_le_left.trans (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ))
    (inf_le_right.trans (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ))

theorem sgCoord_res_left (I I' K : S → ι) (γ : S) :
    (sgP k S ι).presheaf.map
      (homOfLE (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)).op
      (sgCoord k S ι I K γ) =
    (sgPr k S ι γ).appLE (segreD k ι (I γ) ⊓ segreD k ι (I' γ))
      (sgU k S ι I ⊓ sgU k S ι I') (sgW k S ι I I' γ)
      ((ProjSpace k ι).presheaf.map
        (homOfLE (inf_le_left : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I γ))).op
        (segreFrac k ι (I γ) (K γ))) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (sgPr k S ι γ) (sgW k S ι I I' γ)
      (homOfLE (inf_le_left : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I γ))).op)
    (segreFrac k ι (I γ) (K γ))
  have h2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (sgPr k S ι γ) (U := segreD k ι (I γ)) (V := sgU k S ι I)
      (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I γ')) γ)
      (homOfLE (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)).op)
    (segreFrac k ι (I γ) (K γ))
  exact h2.trans h1.symm

theorem sgCoord_res_right (I I' K : S → ι) (γ : S) :
    (sgP k S ι).presheaf.map
      (homOfLE (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')).op
      (sgCoord k S ι I' K γ) =
    (sgPr k S ι γ).appLE (segreD k ι (I γ) ⊓ segreD k ι (I' γ))
      (sgU k S ι I ⊓ sgU k S ι I') (sgW k S ι I I' γ)
      ((ProjSpace k ι).presheaf.map
        (homOfLE (inf_le_right : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I' γ))).op
        (segreFrac k ι (I' γ) (K γ))) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (sgPr k S ι γ) (sgW k S ι I I' γ)
      (homOfLE (inf_le_right : segreD k ι (I γ) ⊓ segreD k ι (I' γ) ≤ segreD k ι (I' γ))).op)
    (segreFrac k ι (I' γ) (K γ))
  have h2 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (sgPr k S ι γ) (U := segreD k ι (I' γ)) (V := sgU k S ι I')
      (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ)
      (homOfLE (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')).op)
    (segreFrac k ι (I' γ) (K γ))
  exact h2.trans h1.symm

theorem sgCoord_trans (I I' K : S → ι) (γ : S) :
    (sgP k S ι).presheaf.map
      (homOfLE (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)).op
      (sgCoord k S ι I K γ) =
    (sgP k S ι).presheaf.map
      (homOfLE (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)).op
      (sgCoord k S ι I I' γ) *
    (sgP k S ι).presheaf.map
      (homOfLE (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')).op
      (sgCoord k S ι I' K γ) := by
  rw [sgCoord_res_left, sgCoord_res_left, sgCoord_res_right, ← map_mul]
  congr 1
  exact away_res_mul (MvPolynomial.homogeneousSubmodule ι k) (segreX_mem k ι (I γ))
    (segreX_mem k ι (I' γ)) (segreX_mem k ι (K γ))

noncomputable def sgConst : k →+* Γ(sgP k S ι, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (WidePullback.base (fun _ : S => ProjSpace.toSpec k ι)).appTop).hom

noncomputable def sgRes {U V : (sgP k S ι).Opens} (h : V ≤ U) :
    Γ(sgP k S ι, U) →+* Γ(sgP k S ι, V) :=
  ((sgP k S ι).presheaf.map (homOfLE h).op).hom

theorem sgRes_comp {U V W : (sgP k S ι).Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (x : Γ(sgP k S ι, U)) :
    sgRes k S ι h₂ (sgRes k S ι h₁ x) = sgRes k S ι (h₂.trans h₁) x := by
  unfold sgRes
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

noncomputable def sgRing (I : S → ι) :
    MvPolynomial (S → ι) k →+* Γ(sgP k S ι, sgU k S ι I) :=
  MvPolynomial.eval₂Hom
    ((sgRes k S ι (le_top : sgU k S ι I ≤ ⊤)).comp (sgConst k S ι))
    (fun K => ∏ γ, sgCoord k S ι I K γ)

theorem sgRing_X (I K : S → ι) :
    sgRing k S ι I (MvPolynomial.X K) = ∏ γ, sgCoord k S ι I K γ :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem sgRing_C (I : S → ι) (t : k) :
    sgRing k S ι I (MvPolynomial.C t) =
      sgRes k S ι (le_top : sgU k S ι I ≤ ⊤) (sgConst k S ι t) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem sgRing_X_self (I : S → ι) :
    sgRing k S ι I (MvPolynomial.X I) = 1 := by
  rw [sgRing_X]
  exact Finset.prod_eq_one fun γ _ => sgCoord_self k S ι I γ

theorem sgRes_left_X (I I' K : S → ι) :
    sgRes k S ι (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)
        (sgRing k S ι I (MvPolynomial.X K)) =
      sgRes k S ι (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)
          (sgRing k S ι I (MvPolynomial.X I')) *
        sgRes k S ι (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')
          (sgRing k S ι I' (MvPolynomial.X K)) := by
  simp only [sgRing_X, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun γ _ => ?_
  exact sgCoord_trans k S ι I I' K γ

theorem sgRes_left_C (I I' : S → ι) (t : k) :
    sgRes k S ι (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)
        (sgRing k S ι I (MvPolynomial.C t)) =
      sgRes k S ι (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')
        (sgRing k S ι I' (MvPolynomial.C t)) := by
  rw [sgRing_C, sgRing_C, sgRes_comp, sgRes_comp]

noncomputable def sgUnit (I I' : S → ι) :
    Γ(sgP k S ι, sgU k S ι I ⊓ sgU k S ι I')ˣ where
  val := sgRes k S ι (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)
    (sgRing k S ι I (MvPolynomial.X I'))
  inv := sgRes k S ι (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')
    (sgRing k S ι I' (MvPolynomial.X I))
  val_inv := by
    rw [← sgRes_left_X k S ι I I' I, sgRing_X_self, map_one]
  inv_val := by
    rw [mul_comm, ← sgRes_left_X k S ι I I' I, sgRing_X_self, map_one]

theorem sgRing_scale (I I' : S → ι) {d : ℕ} {a : MvPolynomial (S → ι) k}
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (S → ι) k d) :
    sgRes k S ι (inf_le_left : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I)
        (sgRing k S ι I a) =
      (sgUnit k S ι I I' : Γ(sgP k S ι, sgU k S ι I ⊓ sgU k S ι I')) ^ d *
        sgRes k S ι (inf_le_right : sgU k S ι I ⊓ sgU k S ι I' ≤ sgU k S ι I')
          (sgRing k S ι I' a) :=
  scale_homogeneous ((sgRes k S ι inf_le_left).comp (sgRing k S ι I))
    ((sgRes k S ι inf_le_right).comp (sgRing k S ι I')) _
    (fun K => sgRes_left_X k S ι I I' K) (fun t => sgRes_left_C k S ι I I' t)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp ha)

theorem sgRing_irrelevant (I : S → ι) :
    Ideal.map ((sgU k S ι I).topIso.inv.hom.comp (sgRing k S ι I))
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k)).toIdeal =
      ⊤ := by
  have hmem : (MvPolynomial.X I : MvPolynomial (S → ι) k) ∈
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (S → ι) k)).toIdeal := by
    refine (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne (MvPolynomial.homogeneousSubmodule (S → ι) k)
      (segreX_mem k (S → ι) I) (by norm_num)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem) ?_
  rw [RingHom.comp_apply, sgRing_X_self, map_one]
  exact isUnit_one

theorem sgU_iSup : ⨆ I : S → ι, sgU k S ι I = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : ∀ γ, ∃ i : ι, sgPr k S ι γ z ∈ segreD k ι i := by
    intro γ
    have h := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule ι k)
      (MvPolynomial.X : ι → MvPolynomial ι k) (irrelevant_le_span_X k ι)
    have hmem : sgPr k S ι γ z ∈ (⨆ i : ι, segreD k ι i) := by rw [h]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hmem
  choose I hI using hz
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨I, ?_⟩
  rw [Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation.mem_iInf_opens]
  intro γ
  exact hI γ

theorem sgBasicOpen_le (I I' : S → ι) :
    (sgP k S ι).basicOpen (sgRing k S ι I' (MvPolynomial.X I)) ≤ sgU k S ι I := by
  classical
  rw [sgRing_X]
  refine le_iInf fun γ => ?_
  have h1 : (sgP k S ι).basicOpen (∏ γ', sgCoord k S ι I' I γ') ≤
      (sgP k S ι).basicOpen (sgCoord k S ι I' I γ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ), Scheme.basicOpen_mul]
    exact inf_le_left
  refine h1.trans ?_
  have e : sgCoord k S ι I' I γ = (sgP k S ι).presheaf.map
      (homOfLE (iInf_le (fun γ' => sgPr k S ι γ' ⁻¹ᵁ segreD k ι (I' γ')) γ)).op
      ((sgPr k S ι γ).app (segreD k ι (I' γ)) (segreFrac k ι (I' γ) (I γ))) := rfl
  rw [e]
  erw [Scheme.basicOpen_res]
  rw [← Scheme.Hom.preimage_basicOpen]
  exact inf_le_right.trans (Scheme.Hom.preimage_mono (sgPr k S ι γ)
    (basicOpen_awayToSection_le (MvPolynomial.homogeneousSubmodule ι k) (segreX_mem k ι (I' γ))
      (segreX_mem k ι (I γ))))

/-- A morphism glued from the ring maps `sgRing` lies over `Spec k`: on a chart `D₊(y_I)` the
structure morphism is computed from the image of the constant `a • y_I / y_I`. -/
theorem sg_over (s : sgP k S ι ⟶ ProjSpace k (S → ι))
    (hs : ∀ I : S → ι,
      s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
        sgU k S ι I)
    (hsA : ∀ (I : S → ι) {r : MvPolynomial (S → ι) k} {n : ℕ} (hn : 0 < n)
        (hr : r ∈ MvPolynomial.homogeneousSubmodule (S → ι) k n)
        (hV : sgU k S ι I ≤ s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) r)
        (m : ℕ) (a : MvPolynomial (S → ι) k)
        (ha : a ∈ MvPolynomial.homogeneousSubmodule (S → ι) k (m • n)),
        (s.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) r) (sgU k S ι I)
            hV ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (S → ι) k) r).hom
              (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (S → ι) k)
                hr m a ha))) * (sgRing k S ι I r) ^ m = sgRing k S ι I a) :
    s ≫ ProjSpace.toSpec k (S → ι) = WidePullback.base (fun _ : S => ProjSpace.toSpec k ι) := by
  have hcov : TopologicalSpace.IsOpenCover (fun I => sgU k S ι I) := sgU_iSup k S ι
  refine ((sgP k S ι).openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun (I : S → ι) => ?_
  change (sgU k S ι I).ι ≫ s ≫ ProjSpace.toSpec k (S → ι) =
    (sgU k S ι I).ι ≫ WidePullback.base (fun _ : S => ProjSpace.toSpec k ι)
  have hi : (MvPolynomial.X I : MvPolynomial (S → ι) k) ∈
      MvPolynomial.homogeneousSubmodule (S → ι) k 1 := segreX_mem k (S → ι) I
  have h₁ : sgU k S ι I ≤ s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
      (MvPolynomial.X I) := (hs I).ge
  let e := Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (S → ι) k)
    (MvPolynomial.X I) hi one_pos
  let F : (sgU k S ι I).toScheme ⟶ Spec (.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I))) :=
    s.resLE _ (sgU k S ι I) h₁ ≫ e.hom
  have hF : F ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) hi
      one_pos = (sgU k S ι I).ι ≫ s := by
    simp [F, ← Proj.basicOpenIsoSpec_inv_ι _ (MvPolynomial.X I) hi one_pos,
      Scheme.Hom.resLE_comp_ι, e]
  have cF := Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation.const_pullback
    (k := k) I (sgU k S ι I) s hi F hF
  have rF := Helpers_lem_tzn1_lg_equivariant_embedding_segre_permutation.rho_resLE
    (k := k) I (sgU k S ι I) s hi h₁
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of k)).inv ≫ ((sgU k S ι I).ι ≫ s ≫ ProjSpace.toSpec k (S → ι)).appTop
    = (Scheme.ΓSpecIso (.of k)).inv ≫
      ((sgU k S ι I).ι ≫ WidePullback.base (fun _ : S => ProjSpace.toSpec k ι)).appTop
  rw [← cF]
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  have ha' : (MvPolynomial.C a * MvPolynomial.X I : MvPolynomial (S → ι) k) ∈
      MvPolynomial.homogeneousSubmodule (S → ι) k (1 • 1) := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using (MvPolynomial.isHomogeneous_C _ a).mul (MvPolynomial.isHomogeneous_X k I)
  have hy : HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (S → ι) k)
      (Submonoid.powers (MvPolynomial.X I)) (algebraMap k _ a) =
      HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (S → ι) k) hi 1
        (MvPolynomial.C a * MvPolynomial.X I) ha' := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    show Localization.mk (algebraMap k (MvPolynomial (S → ι) k) a) 1 = _
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [MvPolynomial.algebraMap_eq, mul_comm]⟩
  have h1 := hsA I one_pos hi h₁ 1 (MvPolynomial.C a * MvPolynomial.X I) ha'
  rw [map_mul, sgRing_X_self, pow_one, mul_one, sgRing_C] at h1
  have h2 := ConcreteCategory.congr_hom rF
    (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (S → ι) k)
      (Submonoid.powers (MvPolynomial.X I)) (algebraMap k _ a))
  rw [hy] at h2
  rw [mul_one] at h1
  have h3 : (sgU k S ι I).topIso.inv (sgRes k S ι (le_top : sgU k S ι I ≤ ⊤) (sgConst k S ι a)) =
      (sgU k S ι I).ι.appTop (sgConst k S ι a) := by
    have := topIso_hom_ι_appTop (X := sgP k S ι) (sgU k S ι I) (sgConst k S ι a)
    have h5 : (sgU k S ι I).topIso.inv ((sgU k S ι I).topIso.hom
        ((sgU k S ι I).ι.appTop (sgConst k S ι a))) = (sgU k S ι I).ι.appTop (sgConst k S ι a) :=
      ConcreteCategory.congr_hom (sgU k S ι I).topIso.hom_inv_id _
    rw [this] at h5
    exact h5
  calc _ = ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I)))).inv ≫
        F.appTop).hom (HomogeneousLocalization.fromZeroRingHom
          (MvPolynomial.homogeneousSubmodule (S → ι) k)
          (Submonoid.powers (MvPolynomial.X I)) (algebraMap k _ a)) := rfl
    _ = ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I)))).inv ≫
        F.appTop).hom (HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (S → ι) k) hi 1
        (MvPolynomial.C a * MvPolynomial.X I) ha') := by rw [hy]
    _ = _ := h2
    _ = (sgU k S ι I).topIso.inv ((sgRes k S ι (le_top : sgU k S ι I ≤ ⊤)) (sgConst k S ι a)) :=
        congrArg _ h1
    _ = _ := h3
    _ = _ := by
      rw [Scheme.Hom.comp_appTop]
      rfl

/-- The Segre morphism over `Spec k`, for an index type `S : Type u`. -/
theorem exists_segre_over :
    ∃ (s : sgP k S ι ⟶ ProjSpace k (S → ι))
      (_ : s ≫ ProjSpace.toSpec k (S → ι) = WidePullback.base (fun _ : S => ProjSpace.toSpec k ι))
      (hsU : ∀ I : S → ι,
        s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
          ⨅ γ, sgPr k S ι γ ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k) (MvPolynomial.X (I γ))),
      ∀ I K : S → ι,
        (s.appLE _ _ (hsU I).ge).hom
            ((Proj.awayToSection _ (MvPolynomial.X I)).hom
              (HomogeneousLocalization.Away.mk _
                (Stacks.AlgebraicGeometry.PolyChart.X_mem_one k I)
                1 (MvPolynomial.X K) (by simpa using MvPolynomial.isHomogeneous_X k K))) =
          ∏ γ, ((sgPr k S ι γ).appLE _ _
              (iInf_le (fun γ => sgPr k S ι γ ⁻¹ᵁ
                Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι k)
                  (MvPolynomial.X (I γ))) γ)).hom
            ((Proj.awayToSection _ (MvPolynomial.X (I γ))).hom
              (HomogeneousLocalization.Away.mk _
                (Stacks.AlgebraicGeometry.PolyChart.X_mem_one k (I γ))
                1 (MvPolynomial.X (K γ))
                (by simpa using MvPolynomial.isHomogeneous_X k (K γ)))) := by
  obtain ⟨s, hsU, hsA⟩ := exists_glue_proj (MvPolynomial.homogeneousSubmodule (S → ι) k)
    (fun I : S → ι => sgU k S ι I) (sgU_iSup k S ι) (fun I => sgRing k S ι I)
    (fun I => sgRing_irrelevant k S ι I) (fun I I' => sgUnit k S ι I I')
    (fun I I' {d a} ha => sgRing_scale k S ι I I' ha)
  have hs : ∀ I : S → ι,
      s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I) =
        sgU k S ι I := by
    intro I
    apply le_antisymm
    · calc s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k) (MvPolynomial.X I)
          = s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
              (MvPolynomial.X I) ⊓ ⨆ I', sgU k S ι I' := by rw [sgU_iSup, inf_top_eq]
        _ = ⨆ I', (s ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (S → ι) k)
              (MvPolynomial.X I) ⊓ sgU k S ι I') := inf_iSup_eq _ _
        _ ≤ sgU k S ι I := iSup_le fun I' => by
            rw [hsU I' one_pos (segreX_mem k (S → ι) I)]
            exact sgBasicOpen_le k S ι I I'
    · have h := hsU I one_pos (segreX_mem k (S → ι) I)
      rw [sgRing_X_self, Scheme.basicOpen_one] at h
      exact inf_eq_right.mp h
  refine ⟨s, sg_over k S ι s hs (fun I {r n} hn hr hV m a ha => hsA I hn hr hV m a ha), hs,
    fun I K => ?_⟩
  have h := hsA I one_pos (segreX_mem k (S → ι) I) (hs I).ge 1 (MvPolynomial.X K)
    (segreX_mem k (S → ι) K)
  rw [sgRing_X_self, one_pow, mul_one, sgRing_X] at h
  exact h


end SegreU

/-- The right action of `G` on `S → ι` by permuting the factors: `(I <• γ) σ = I (σ γ⁻¹)`,
where `S` is identified with `G` by `e`. -/
abbrev permSMul {G S ι : Type*} [Group G] (e : S ≃ G) : MulAction Gᵐᵒᵖ (S → ι) where
  smul g I := fun σ => I (e.symm (e σ * (MulOpposite.unop g)⁻¹))
  one_smul I := by
    funext σ
    show I (e.symm (e σ * (MulOpposite.unop (1 : Gᵐᵒᵖ))⁻¹)) = I σ
    simp
  mul_smul g h I := by
    funext σ
    show I (e.symm (e σ * (MulOpposite.unop (g * h))⁻¹)) =
      I (e.symm (e (e.symm (e σ * (MulOpposite.unop g)⁻¹)) * (MulOpposite.unop h)⁻¹))
    simp [mul_assoc]

end Helpers_lem_tzn1_lg_equivariant_embedding_projective
