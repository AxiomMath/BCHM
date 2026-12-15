module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Image
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.GenericUntouched
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedTorusBundle
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth

/-!
# The log smooth coarse model is birational onto its image

Fix a base scheme `B`. Consider a cobordant sequence `(W_n, T_n) → ⋯ → (W_0, 1)`
(`CobordantSequence`) on a log smooth `B`-scheme `W_0`, where `W_n` carries an action of the torus
`T_n`, and write `σ_{n,0} : W_n → W_0` for the composite of its morphisms. Let `Z ⊆ W_n` be an
irreducible `T_n`-stable closed `B`-submanifold, `d` a coarse datum for `Z`, and `(Z♮, D♮, f♮, q)`
the log smooth coarse model of `d` (`CobordantSequence.CoarseDatum.logSmoothCoarseModel`). Let
`Z_0` be the closure of `σ_{n,0}(Z)` in `W_0` with its reduced structure. Then `q : Z♮ → W_0`
factors through `Z_0`, and there is a dense open `O_2 ⊆ Z_0` such that `q` restricts to an
isomorphism `q⁻¹(O_2) → O_2`.

## Main results

* `CobordantSequence.CoarseDatum.exists_isIso_logSmoothCoarseModel_restrict`: the morphism `q`
  of the log smooth coarse model factors through `Z_0`, and is an isomorphism over a dense open
  subset of `Z_0`.

## Implementation notes

* `Z_0` is the closed subscheme of `W_0` cut out by the vanishing ideal
  (`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`) of the closure of `σ_{n,0}(Z)`;
  a vanishing ideal is radical, which is the reduced structure.
* "`q` restricts to an isomorphism `q⁻¹(O_2) → O_2`" is stated through the factorization
  `q' : Z♮ → Z_0` of `q` through the closed immersion `Z_0 → W_0` (unique, as a closed immersion
  is a monomorphism): `q' ∣_ O_2 : q'⁻¹(O_2) → O_2` is an isomorphism.
* The composite `σ_{n,0}` is computed by recursion on the sequence, as in
  `CobordantSequence.CoarseDatum`.
* [J. Włodarczyk, *Cobordant blow-ups*] assumes `W_0` quasi-projective; the statement here
  does not need it.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  TopologicalSpace

universe u

namespace MMP

private theorem restrict_le_aux {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) :
    IsPullback (f ∣_ V) (X.homOfLE (f.preimage_mono h)) (Y.homOfLE h) (f ∣_ U) := by
  refine (IsPullback.of_right (h₁₁ := X.homOfLE (f.preimage_mono h)) (h₁₂ := (f ⁻¹ᵁ U).ι)
    (h₂₁ := Y.homOfLE h) (h₂₂ := U.ι) (v₁₁ := f ∣_ V) (v₁₂ := f ∣_ U) (v₁₃ := f) ?_ ?_
    (isPullback_morphismRestrict f U).flip).flip
  · simpa using (isPullback_morphismRestrict f V).flip
  · exact (morphismRestrict_homOfLE f V U h).symm

private theorem isIso_restrict_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)
    (hf : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  have := MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u})
    (restrict_le_aux f h).flip ((MorphismProperty.isomorphisms.iff _).2 hf)
  exact (MorphismProperty.isomorphisms.iff _).1 this

private theorem isClosedImmersion_restrict_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (h : V ≤ U) (hf : IsClosedImmersion (f ∣_ U)) : IsClosedImmersion (f ∣_ V) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (restrict_le_aux f h).flip hf

private theorem isClosedImmersion_restrict_of_comp {A B C : Scheme.{u}} (q : A ⟶ B) (ι : B ⟶ C)
    (f : A ⟶ C) (h : q ≫ ι = f) [IsClosedImmersion ι] (O : C.Opens)
    (hf : IsClosedImmersion (f ∣_ O)) : IsClosedImmersion (q ∣_ (ι ⁻¹ᵁ O)) := by
  subst h
  rw [morphismRestrict_comp] at hf
  exact @IsClosedImmersion.of_comp _ _ _ (q ∣_ (ι ⁻¹ᵁ O)) (ι ∣_ O) hf _

private theorem restrict_ι_apply {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (f ⁻¹ᵁ V).toScheme) : V.ι ((f ∣_ V) x) = f ((f ⁻¹ᵁ V).ι x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]

private theorem surjective_restrict_of_denseRange {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    [IsClosedImmersion (f ∣_ V)] (hd : DenseRange f) : Function.Surjective (f ∣_ V) := by
  have hcl : IsClosed (Set.range (f ∣_ V)) :=
    (IsClosedImmersion.isClosedEmbedding (f ∣_ V)).isClosed_range
  have hdense : DenseRange (f ∣_ V) := by
    rw [DenseRange, dense_iff_inter_open]
    intro N hN hne
    obtain ⟨n, hn⟩ := hne
    have hopen : IsOpen (V.ι '' N) := V.ι.isOpenEmbedding.isOpenMap _ hN
    have hn' : V.ι n ∈ V.ι '' N := ⟨n, hn, rfl⟩
    obtain ⟨a, m, hm, hmb⟩ := hd.exists_mem_open hopen ⟨V.ι n, hn'⟩
    have haV : a ∈ f ⁻¹ᵁ V := by
      show f a ∈ V
      rw [← hmb]; exact m.2
    let x : (f ⁻¹ᵁ V).toScheme := ⟨a, haV⟩
    refine ⟨(f ∣_ V) x, ?_, x, rfl⟩
    have : (f ∣_ V) x = m := by
      apply V.ι.injective
      rw [restrict_ι_apply]
      exact hmb.symm
    rw [this]; exact hm
  intro w
  have := hdense.closure_range
  rw [hcl.closure_eq] at this
  exact (Set.eq_univ_iff_forall.1 this w)

/-- A morphism `q = p ≫ g` from a reduced scheme, which is a closed immersion over a
neighbourhood of the point `g ξ`, is birational onto the reduced closure of its image. -/
private theorem exists_isIso_restrict_of_core {Y YZ W : Scheme.{u}} [IsReduced Y] (p : Y ⟶ YZ)
    (g : YZ ⟶ W) (hg : IsClosedMap g) (O₁ : YZ.Opens) (hO₁ : IsIso (p ∣_ O₁)) (U : W.Opens)
    (hU : IsClosedImmersion (g ∣_ U)) (ξ : YZ) (hξ₁ : ξ ∈ O₁) (hξU : g ξ ∈ U)
    (hξ : Set.range g ⊆ closure {g ξ}) (T : Set W) (hT : T = Set.range (p ≫ g)) :
    ∃ q' : Y ⟶ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure T)).subscheme,
      q' ≫ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure T)).subschemeι = p ≫ g ∧
      ∃ O₂ : (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure T)).subscheme.Opens,
        Dense (SetLike.coe O₂) ∧ IsIso (q' ∣_ O₂) := by
  subst hT
  set I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (p ≫ g))) with hI
  have hker : (p ≫ g).ker = I := by
    have h1 : (⊥ : Y.IdealSheafData) = Scheme.IdealSheafData.vanishingIdeal ⊤ := by
      rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
    rw [← Scheme.IdealSheafData.map_bot, h1, Scheme.IdealSheafData.map_vanishingIdeal]
    congr 2
    simp
  haveI : IsClosedImmersion I.subschemeι := inferInstance
  let q' : Y ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι (p ≫ g)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  have hq' : q' ≫ I.subschemeι = p ≫ g := IsClosedImmersion.lift_fac _ _ _
  refine ⟨q', hq', ?_⟩
  haveI := hO₁
  obtain ⟨a, ha⟩ : ∃ a, p a = ξ := by
    have hs : Function.Surjective (p ∣_ O₁) :=
      (ConcreteCategory.bijective_of_isIso (p ∣_ O₁).base).2
    obtain ⟨x, hx⟩ := hs ⟨ξ, hξ₁⟩
    refine ⟨(p ⁻¹ᵁ O₁).ι x, ?_⟩
    have h1 := restrict_ι_apply p O₁ x
    rw [hx] at h1
    exact h1.symm
  have hgξ_mem : g ξ ∈ Set.range (p ≫ g) := ⟨a, by rw [Scheme.Hom.comp_apply, ha]⟩
  have hrangeI : Set.range I.subschemeι = closure (Set.range (p ≫ g)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure]
  have hF : IsClosed (g '' (O₁ : Set YZ)ᶜ) := hg _ O₁.isOpen.isClosed_compl
  have hgξF : g ξ ∉ g '' (O₁ : Set YZ)ᶜ := by
    rintro ⟨y, hy, hyξ⟩
    apply hy
    have hyU : g y ∈ U := by rw [hyξ]; exact hξU
    let y' : (g ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
    let ξ' : (g ⁻¹ᵁ U).toScheme := ⟨ξ, hξU⟩
    have : (g ∣_ U) y' = (g ∣_ U) ξ' := by
      apply U.ι.injective
      rw [restrict_ι_apply, restrict_ι_apply]
      exact hyξ
    have h2 := (IsClosedImmersion.isClosedEmbedding (g ∣_ U)).injective this
    have h3 : y = ξ := congrArg Subtype.val h2
    rw [h3]; exact hξ₁
  let O : W.Opens := U ⊓ ⟨(g '' (O₁ : Set YZ)ᶜ)ᶜ, hF.isOpen_compl⟩
  have hOU : O ≤ U := inf_le_left
  have hgO : g ⁻¹ᵁ O ≤ O₁ := fun y hy => by
    by_contra hyO
    exact (show g y ∈ O from hy).2 ⟨y, hyO, rfl⟩
  have hξO : g ξ ∈ O := ⟨hξU, hgξF⟩
  clear_value O
  haveI hpiso := isIso_restrict_le p hgO hO₁
  haveI hgcl := isClosedImmersion_restrict_le g hOU hU
  have hqcl : IsClosedImmersion ((p ≫ g) ∣_ O) := by
    rw [morphismRestrict_comp]
    haveI : IsClosedImmersion (p ∣_ (g ⁻¹ᵁ O)) := inferInstance
    exact IsClosedImmersion.comp (p ∣_ (g ⁻¹ᵁ O)) (g ∣_ O)
  haveI hq'cl := isClosedImmersion_restrict_of_comp q' I.subschemeι (p ≫ g) hq' O hqcl
  have hclξ : closure (Set.range (p ≫ g)) ⊆ closure {g ξ} :=
    closure_minimal (fun w ⟨a, ha⟩ => hξ ⟨p a, by rw [← ha, Scheme.Hom.comp_apply]⟩)
      isClosed_closure
  refine ⟨I.subschemeι ⁻¹ᵁ O, ?_, ?_⟩
  · obtain ⟨z0, hz0⟩ : g ξ ∈ Set.range I.subschemeι := by
      rw [hrangeI]; exact subset_closure hgξ_mem
    have hz0O : z0 ∈ I.subschemeι ⁻¹ᵁ O := by
      show I.subschemeι z0 ∈ O
      rw [hz0]; exact hξO
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    have hcl : closure {z0} ⊆ closure (SetLike.coe (I.subschemeι ⁻¹ᵁ O)) :=
      closure_mono (Set.singleton_subset_iff.2 hz0O)
    refine hcl ?_
    rw [I.subschemeι.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton, hz0]
    show I.subschemeι z ∈ closure {g ξ}
    exact hclξ (hrangeI ▸ ⟨z, rfl⟩)
  · have hdr : DenseRange q' := by
      rw [DenseRange, dense_iff_closure_eq,
        I.subschemeι.isEmbedding.isInducing.closure_eq_preimage_closure_image]
      have himg : I.subschemeι '' Set.range q' = Set.range (p ≫ g) := by
        rw [← hq', ← Set.range_comp]
        rfl
      rw [himg, ← hrangeI]
      exact Set.preimage_range _
    haveI : Surjective (q' ∣_ (I.subschemeι ⁻¹ᵁ O)) :=
      ⟨surjective_restrict_of_denseRange q' _ hdr⟩
    haveI : IsReduced I.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
    exact isIso_of_isClosedImmersion_of_surjective _

/-- Every scheme of a cobordant sequence is log smooth. -/
private theorem isLogSmoothOver_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- A good quotient is surjective. -/
private theorem surjective_of_isGoodQuotient' {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have h := hπ.image_support_eq_support_map ⊥
    (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
  have hff := hπ
  obtain ⟨haff, -, hV⟩ := hff
  have hker : π.ker = ⊥ := by
    haveI : IsAffineHom π := haff
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (hV U.1 U.2).1
  rw [Scheme.IdealSheafData.map_bot, hker, Scheme.IdealSheafData.support_bot,
    Scheme.IdealSheafData.support_bot] at h
  intro y
  have hy : y ∈ ((⊤ : TopologicalSpace.Closeds Y) : Set Y) := trivial
  rw [← h] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact ⟨x, hx⟩

/-- **The coarse model is birational onto the image.** Let `d` be a coarse datum for an
irreducible `T_n`-stable `B`-submanifold `Z = H.subscheme` of the last scheme `X = W_n` of the
cobordant sequence `S` on `W = W_0`, and let `Z_0` be the closure of `σ_{n,0}(Z)` in `W` with its
reduced structure. Then the morphism `q : Z♮ → W` of the log smooth coarse model of `d` factors
as `q' : Z♮ → Z_0` followed by the inclusion of `Z_0`, and there is a dense open `O_2 ⊆ Z_0`
such that `q'` restricts to an isomorphism `q'⁻¹(O_2) → O_2`. -/
@[mmp "lem_tzn1_qt_coarse_model_birational"]
public theorem CobordantSequence.CoarseDatum.exists_isIso_logSmoothCoarseModel_restrict
    {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData} {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    [IrreducibleSpace H.subscheme]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H) :
    ∃ q' : d.Ytor ⟶ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure
        ((CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :
            X ⟶ W).base '' (H.support : Set X)))).subscheme,
      q' ≫ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure
        ((CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :
            X ⟶ W).base '' (H.support : Set X)))).subschemeι = d.logSmoothCoarseModel.2.2 ∧
      ∃ O₂ : (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure
        ((CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :
            X ⟶ W).base '' (H.support : Set X)))).subscheme.Opens,
        Dense (SetLike.coe O₂) ∧ IsIso (q' ∣_ O₂) := by
  classical
  haveI := d.isIntegral_Ytor
  haveI hne : Nonempty H.subscheme :=
    ⟨(IrreducibleSpace.isIrreducible_univ H.subscheme).nonempty.some⟩
  have hX := isLogSmoothOver_of_cobordantSequence S
  have hZ := hX.subscheme_of_isSubmanifoldOverBase hH
  have hdense := hZ.dense_compl_support
  have hζ : genericPoint H.subscheme ∈
      ((DX.comap H.subschemeι).radical.support : Set H.subscheme)ᶜ := by
    rw [(genericPoint_spec _).mem_open_set_iff
      (Scheme.IdealSheafData.support _).isClosed.isOpen_compl]
    obtain ⟨z, hz⟩ := hdense.nonempty
    exact ⟨z, trivial, hz⟩
  have hζ' : H.subschemeι (genericPoint H.subscheme) ∉ DX.support := by
    intro h
    apply hζ
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
    exact h
  have hUex : ∃ _ : IsOpen S.untouchedLocus, True :=
    Exists.imp (fun _ _ => trivial)
      (CobordantSequence.exists_isOpenImmersion_untouchedLocus_tensor S)
  obtain ⟨hUo, -⟩ := hUex
  have hmem := CobordantSequence.base_mem_untouchedLocus_of_notMem_support S hζ'
  set σ : X ⟶ W := (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :
            X ⟶ W) with hσ
  have hπ : Function.Surjective d.πZ := surjective_of_isGoodQuotient' d.isGoodQuotient_πZ
  set ζ := genericPoint H.subscheme with hζdef
  set ξ := d.πZ ζ with hξdef
  have hclξ : closure {ξ} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨z, rfl⟩ := hπ y
    have hz : z ∈ closure {ζ} := by
      rw [(genericPoint_spec H.subscheme).def]; trivial
    have := image_closure_subset_closure_image d.πZ.continuous ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at this
  haveI : Nonempty d.YZ := ⟨ξ⟩
  obtain ⟨O₁, hO₁d, hO₁iso⟩ := d.exists_isIso_p_restrict
  have hξ₁ : ξ ∈ O₁ := by
    obtain ⟨y, hy⟩ := hO₁d.nonempty
    have : ξ ⤳ y := specializes_iff_mem_closure.2 (by rw [hclξ]; trivial)
    exact this.mem_open O₁.isOpen hy
  haveI := d.isClosedImmersion_ι
  haveI := d.isGrothendieckProjective_ρn.isProper
  have hg : IsClosedMap (d.ι ≫ d.ρn) := (d.ι ≫ d.ρn).isClosedMap
  let U : W.Opens := ⟨S.untouchedLocus, hUo⟩
  haveI hρ : IsIso (d.ρn ∣_ U) := d.isIso_ρn_restrict U subset_rfl
  have hUcl : IsClosedImmersion ((d.ι ≫ d.ρn) ∣_ U) := by
    rw [morphismRestrict_comp]
    haveI : IsClosedImmersion (d.ι ∣_ (d.ρn ⁻¹ᵁ U)) := inferInstance
    haveI : IsClosedImmersion (d.ρn ∣_ U) := inferInstance
    exact IsClosedImmersion.comp (d.ι ∣_ (d.ρn ⁻¹ᵁ U)) (d.ρn ∣_ U)
  have hgξ : (d.ι ≫ d.ρn) ξ = σ (H.subschemeι ζ) := by
    have h1 : d.πZ ≫ d.ι ≫ d.ρn = H.subschemeι ≫ σ := by
      rw [reassoc_of% d.πZ_comp_ι, d.πn_comp_ρn]
    have := congrArg (fun m : H.subscheme ⟶ W => m ζ) h1
    exact (Scheme.Hom.comp_apply d.πZ (d.ι ≫ d.ρn) ζ).symm.trans
      (this.trans (Scheme.Hom.comp_apply H.subschemeι σ ζ))
  have hξU : (d.ι ≫ d.ρn) ξ ∈ U := by
    rw [hgξ]; exact hmem
  have hξ : Set.range (d.ι ≫ d.ρn) ⊆ closure {(d.ι ≫ d.ρn) ξ} := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure {ξ} := by rw [hclξ]; trivial
    have := image_closure_subset_closure_image (d.ι ≫ d.ρn).continuous ⟨y, hy, rfl⟩
    rwa [Set.image_singleton] at this
  have hT : σ.base '' (H.support : Set X) = Set.range (d.p ≫ d.ι ≫ d.ρn) := by
    have h1 := d.range_logSmoothCoarseModel_snd_snd
    show _ = Set.range d.logSmoothCoarseModel.2.2
    rw [h1, ← Scheme.IdealSheafData.range_subschemeι, ← Set.range_comp]
    rfl
  exact exists_isIso_restrict_of_core d.p (d.ι ≫ d.ρn) hg O₁ hO₁iso U hUcl ξ hξ₁ hξU hξ _ hT

end MMP

end
