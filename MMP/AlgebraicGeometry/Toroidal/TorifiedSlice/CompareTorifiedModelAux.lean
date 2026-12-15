module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
Helpers of card `lem_tzn1_qt_slice_torified_compare`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_torified_compare` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_torified_compare

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



/-! ### The diagonalizable group is smooth -/

theorem formallyUnramified_addMonoidAlgebra_aux {k : Type u} [Field k] [CharZero k]
    {N : Type u} [AddCommGroup N] [Finite N] :
    Algebra.FormallyUnramified k (AddMonoidAlgebra k N) := by
  classical
  haveI := Fintype.ofFinite N
  set d : ℕ := Fintype.card N with hd
  have hdN : ∀ b : N, d • b = 0 := fun b => card_nsmul_eq_zero
  have hmon : ∀ b : N, KaehlerDifferential.D k (AddMonoidAlgebra k N)
      (AddMonoidAlgebra.single b (1 : k)) = 0 := by
    intro b
    have hx : IsUnit (AddMonoidAlgebra.single b (1 : k)) := by
      refine Units.isUnit ⟨_, AddMonoidAlgebra.single (-b) 1, ?_, ?_⟩ <;>
        simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    have hpow : (AddMonoidAlgebra.single b (1 : k)) ^ d = 1 := by
      rw [AddMonoidAlgebra.single_pow, hdN, AddMonoidAlgebra.one_def]
      simp
    have h1 := (KaehlerDifferential.D k (AddMonoidAlgebra k N)).leibniz_pow
      (AddMonoidAlgebra.single b (1 : k)) d
    rw [hpow, Derivation.map_one_eq_zero] at h1
    have hdS : IsUnit (d : AddMonoidAlgebra k N) := by
      have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have : IsUnit (d : k) := hd0.isUnit
      simpa using this.map (algebraMap k (AddMonoidAlgebra k N))
    have hu : IsUnit ((d : AddMonoidAlgebra k N) *
        (AddMonoidAlgebra.single b (1 : k)) ^ (d - 1)) := hdS.mul (hx.pow _)
    have h2 : ((d : AddMonoidAlgebra k N) * (AddMonoidAlgebra.single b (1 : k)) ^ (d - 1)) •
        KaehlerDifferential.D k (AddMonoidAlgebra k N) (AddMonoidAlgebra.single b (1 : k)) = 0 := by
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
      exact h1.symm
    obtain ⟨u, hu'⟩ := hu
    rw [← hu'] at h2
    simpa using h2
  have hall : ∀ s : AddMonoidAlgebra k N,
      KaehlerDifferential.D k (AddMonoidAlgebra k N) s = 0 := by
    intro s
    induction s using AddMonoidAlgebra.induction_on with
    | of m => simpa [AddMonoidAlgebra.of_apply] using hmon m
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x hx =>
      rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, hx]
      simp
  have hsub : Subsingleton (KaehlerDifferential k (AddMonoidAlgebra k N)) := by
    have h := KaehlerDifferential.span_range_derivation k (AddMonoidAlgebra k N)
    have hr : Set.range (KaehlerDifferential.D k (AddMonoidAlgebra k N)) ⊆ {0} := by
      rintro _ ⟨s, rfl⟩; exact hall s
    have h0 : (⊤ : Submodule (AddMonoidAlgebra k N)
        (KaehlerDifferential k (AddMonoidAlgebra k N))) = ⊥ := by
      rw [← h, eq_bot_iff]
      exact (Submodule.span_mono hr).trans (by simp)
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule (AddMonoidAlgebra k N)
        (KaehlerDifferential k (AddMonoidAlgebra k N))) := h0 ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule (AddMonoidAlgebra k N)
        (KaehlerDifferential k (AddMonoidAlgebra k N))) := h0 ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  exact ⟨hsub⟩

/-- The group scheme `Spec k[N]` of a finite abelian group `N` is smooth over a field of
characteristic zero. -/
theorem smooth_finite_diagonalizable_aux {k : Type u} [Field k] [CharZero k] {N : Type u}
    [AddCommGroup N] [Finite N] :
    Smooth ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))).hom := by
  haveI := formallyUnramified_addMonoidAlgebra_aux (k := k) (N := N)
  haveI : Module.Finite k (AddMonoidAlgebra k N) := inferInstance
  haveI : Module.Free k (AddMonoidAlgebra k N) := inferInstance
  haveI : Algebra.FinitePresentation k (AddMonoidAlgebra k N) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.Etale k (AddMonoidAlgebra k N) :=
    Algebra.Etale.of_formallyUnramified_of_flat
  haveI : Algebra.Smooth k (AddMonoidAlgebra k N) := inferInstance
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-! ### A log smooth scheme is locally noetherian -/

theorem isLocallyNoetherian_of_lft_aux {X Y : Scheme.{u}} (g : X ⟶ Y)
    [LocallyOfFiniteType g] [IsLocallyNoetherian Y] : IsLocallyNoetherian X := by
  have h : ∀ x : X, ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1) (h : U.1 ≤ g ⁻¹ᵁ V.1),
      IsNoetherianRing Γ(X, U.1) := by
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := g x) (U := ⊤)
      trivial
    obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x)
      (U := g ⁻¹ᵁ V) hxV
    refine ⟨⟨V, hV⟩, ⟨U, hU⟩, hxU, hsub, ?_⟩
    have hft := HasRingHomProperty.appLE @LocallyOfFiniteType g inferInstance ⟨V, hV⟩ ⟨U, hU⟩ hsub
    letI := (g.appLE V U hsub).hom.toAlgebra
    haveI : Algebra.FiniteType Γ(Y, V) Γ(X, U) := hft
    haveI : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    exact Algebra.FiniteType.isNoetherianRing Γ(Y, V) Γ(X, U)
  choose V U hxU hle hN using h
  refine isLocallyNoetherian_of_affine_cover (S := U) ?_ hN
  rw [eq_top_iff]
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩


theorem lft_chain_aux {U P Z S : Scheme.{u}} {N : Type u} [Finite N] (ψ : U ⟶ 𝔸(N; P))
    [Etale ψ] (a : P ⟶ Z) [LocallyOfFiniteType a] (z : Z ⟶ S) [LocallyOfFiniteType z] :
    LocallyOfFiniteType (ψ ≫ (𝔸(N; P) ↘ P) ≫ a ≫ z) := by
  infer_instance


theorem isNoetherianRing_of_faithfullyFlat_aux {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A :=
  (isNoetherianRing_iff_ideal_fg _).2 fun I =>
    Ideal.FG.of_FG_map_of_faithfullyFlat (R := A) (S := B)
      (IsNoetherian.noetherian (Ideal.map (algebraMap A B) I))

theorem isOpenMap_of_etale_aux {X Y : Scheme.{u}} (φ : X ⟶ Y) [Etale φ] :
    IsOpenMap φ := by
  haveI : Flat φ := inferInstance
  haveI : LocallyOfFinitePresentation φ := inferInstance
  haveI : UniversallyOpen φ := UniversallyOpen.of_flat φ
  exact Scheme.Hom.isOpenMap φ

theorem noetherian_sections_of_surjective_aux {W U : Scheme.{u}} (φ : U ⟶ W) [Etale φ]
    [IsLocallyNoetherian U] (V : W.affineOpens) (V' : U.affineOpens) (hVV' : V'.1 ≤ φ ⁻¹ᵁ V.1)
    (hsurj : ∀ y ∈ V.1, ∃ x ∈ V'.1, φ x = y) : IsNoetherianRing Γ(W, V.1) := by
  letI : Algebra Γ(W, V.1) Γ(U, V'.1) := (φ.appLE V.1 V'.1 hVV').hom.toAlgebra
  haveI : Algebra.Etale Γ(W, V.1) Γ(U, V'.1) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.appLE @Etale φ inferInstance V V' hVV')
  haveI : Module.Flat Γ(W, V.1) Γ(U, V'.1) := inferInstance
  haveI : Module.FaithfullyFlat Γ(W, V.1) Γ(U, V'.1) := by
    have hV : IsAffineOpen V.1 := V.2
    have hV' : IsAffineOpen V'.1 := V'.2
    refine Module.FaithfullyFlat.of_comap_surjective ?_
    intro q
    have hmem : hV.fromSpec q ∈ V.1 := hV.range_fromSpec.subset ⟨q, rfl⟩
    obtain ⟨x, hx, hxq⟩ := hsurj (hV.fromSpec q) hmem
    let q' : Spec Γ(U, V'.1) := hV'.primeIdealOf ⟨x, hx⟩
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec φ hV hV' hVV'
    have h3 : hV.fromSpec ((Spec.map (φ.appLE V.1 V'.1 hVV')) q') = φ (hV'.fromSpec q') :=
      congrArg (fun F => F q') h1
    have h4 : hV'.fromSpec q' = x := hV'.fromSpec_primeIdealOf ⟨x, hx⟩
    refine ⟨q', ?_⟩
    apply Scheme.Hom.injective hV.fromSpec
    exact h3.trans ((congrArg φ h4).trans hxq)
  haveI : IsNoetherianRing Γ(U, V'.1) := IsLocallyNoetherian.component_noetherian V'
  exact isNoetherianRing_of_faithfullyFlat_aux (A := Γ(W, V.1)) (B := Γ(U, V'.1))







/-- A set containing all generic points of irreducible components of a quasi-sober space is
dense. -/
theorem dense_of_genericPoints_subset_aux {Y : Type*} [TopologicalSpace Y] [QuasiSober Y]
    {U : Set Y} (h : genericPoints Y ⊆ U) : Dense U := by
  intro x
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hηmem : η ∈ genericPoints Y := by
    change closure {η} ∈ irreducibleComponents Y
    rw [hη.def]; exact irreducibleComponent_mem_irreducibleComponents x
  have hx : x ∈ irreducibleComponent x := mem_irreducibleComponent
  rw [← hη.def] at hx
  exact closure_mono (Set.singleton_subset_iff.2 (h hηmem)) hx



theorem exists_diagonal_modObj_aux {C : Type*} [Category C] [MonoidalCategory C]
    (G : C) [MonObj G] {A B Cc P : C} [ModObj G A] [ModObj G B] [ModObj G Cc]
    (f : A ⟶ Cc) (g : B ⟶ Cc) [IsModHom G f] [IsModHom G g]
    (p₁ : P ⟶ A) (p₂ : P ⟶ B) (w : p₁ ≫ f = p₂ ≫ g)
    (hext : ∀ {W : C} (a b : W ⟶ P), a ≫ p₁ = b ≫ p₁ → a ≫ p₂ = b ≫ p₂ → a = b)
    (hlift : ∀ {W : C} (a : W ⟶ A) (b : W ⟶ B), a ≫ f = b ≫ g →
      ∃ c : W ⟶ P, c ≫ p₁ = a ∧ c ≫ p₂ = b) :
    ∃ _ : ModObj G P, IsModHom G p₁ ∧ IsModHom G p₂ := by
  have hf : ModObj.smul (M := G) (X := A) ≫ f = G ◁ f ≫ ModObj.smul (M := G) (X := Cc) :=
    IsModHom.smul_hom (A := G) (f := f)
  have hg : ModObj.smul (M := G) (X := B) ≫ g = G ◁ g ≫ ModObj.smul (M := G) (X := Cc) :=
    IsModHom.smul_hom (A := G) (f := g)
  have hc : (G ◁ p₁ ≫ ModObj.smul (M := G) (X := A)) ≫ f =
      (G ◁ p₂ ≫ ModObj.smul (M := G) (X := B)) ≫ g := by
    rw [Category.assoc, hf, Category.assoc, hg, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, w]
  obtain ⟨s, hs₁, hs₂⟩ := hlift _ _ hc
  have key : ∀ {Y : C} [ModObj G Y] (q : P ⟶ Y), s ≫ q = G ◁ q ≫ ModObj.smul (M := G) (X := Y) →
      (MonObj.one ▷ P ≫ s) ≫ q = (λ_ P).hom ≫ q ∧
      (MonObj.mul ▷ P ≫ s) ≫ q = ((α_ G G P).hom ≫ G ◁ s ≫ s) ≫ q := by
    intro Y _ q hq
    constructor
    · rw [Category.assoc, hq, ← Category.assoc, ← whisker_exchange, Category.assoc,
        ModObj.one_smul_self, leftUnitor_naturality]
    · rw [Category.assoc, hq, ← Category.assoc, ← whisker_exchange, Category.assoc,
        ModObj.mul_smul_self]
      rw [← Category.assoc ((G ⊗ G) ◁ q), associator_naturality_right]
      simp only [Category.assoc]
      rw [hq]
      have e : G ◁ s ≫ G ◁ q ≫ ModObj.smul (M := G) (X := Y) =
          G ◁ G ◁ q ≫ G ◁ ModObj.smul (M := G) (X := Y) ≫ ModObj.smul (M := G) (X := Y) := by
        rw [← whiskerLeft_comp_assoc, hq, whiskerLeft_comp_assoc]
      rw [e]
  have hone : MonObj.one ▷ P ≫ s = (λ_ P).hom :=
    hext _ _ ((key p₁ hs₁).1) ((key p₂ hs₂).1)
  have hmul : MonObj.mul ▷ P ≫ s = (α_ G G P).hom ≫ G ◁ s ≫ s :=
    hext _ _ ((key p₁ hs₁).2) ((key p₂ hs₂).2)
  letI inst : ModObj G P := ⟨s, hone, hmul⟩
  exact ⟨inst, ⟨hs₁⟩, ⟨hs₂⟩⟩

/-- The fibre product of two morphisms of `S₀`-schemes, as an `S₀`-scheme. -/
noncomputable abbrev pbObj {S₀ : Scheme.{u}} {A B Cc : Over S₀} (f : A ⟶ Cc)
    (g : B ⟶ Cc) : Over S₀ := Over.mk (pullback.fst f.left g.left ≫ A.hom)

noncomputable abbrev pbFst {S₀ : Scheme.{u}} {A B Cc : Over S₀} (f : A ⟶ Cc)
    (g : B ⟶ Cc) : pbObj f g ⟶ A := Over.homMk (pullback.fst f.left g.left)

theorem pbSnd_w {S₀ : Scheme.{u}} {A B Cc : Over S₀} (f : A ⟶ Cc) (g : B ⟶ Cc) :
    pullback.snd f.left g.left ≫ B.hom = (pbObj f g).hom := by
  dsimp only [pbObj, Over.mk_hom]
  rw [← Over.w g, ← Over.w f, ← Category.assoc, ← Category.assoc, pullback.condition]

noncomputable abbrev pbSnd {S₀ : Scheme.{u}} {A B Cc : Over S₀} (f : A ⟶ Cc)
    (g : B ⟶ Cc) : pbObj f g ⟶ B := Over.homMk (pullback.snd f.left g.left) (pbSnd_w f g)

theorem pb_hom_ext {S₀ : Scheme.{u}} {A B Cc W : Over S₀} (f : A ⟶ Cc) (g : B ⟶ Cc)
    (a b : W ⟶ pbObj f g) (h₁ : a ≫ pbFst f g = b ≫ pbFst f g)
    (h₂ : a ≫ pbSnd f g = b ≫ pbSnd f g) : a = b := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact congrArg Over.Hom.left h₁
  · exact congrArg Over.Hom.left h₂

theorem pb_lift {S₀ : Scheme.{u}} {A B Cc W : Over S₀} (f : A ⟶ Cc) (g : B ⟶ Cc)
    (a : W ⟶ A) (b : W ⟶ B) (h : a ≫ f = b ≫ g) :
    ∃ c : W ⟶ pbObj f g, c ≫ pbFst f g = a ∧ c ≫ pbSnd f g = b := by
  have h' : a.left ≫ f.left = b.left ≫ g.left := congrArg Over.Hom.left h
  refine ⟨Over.homMk (pullback.lift a.left b.left h') (by
    dsimp only [pbObj, Over.mk_hom]
    rw [pullback.lift_fst_assoc, Over.w a]), ?_, ?_⟩
  · exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  · exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem exists_diagonal_modObj_over_aux {S₀ : Scheme.{u}} (G : Over S₀) [MonObj G]
    {A B Cc : Over S₀} [ModObj G A] [ModObj G B] [ModObj G Cc] (f : A ⟶ Cc) (g : B ⟶ Cc)
    [IsModHom G f] [IsModHom G g] :
    ∃ _ : ModObj G (pbObj f g), IsModHom G (pbFst f g) ∧ IsModHom G (pbSnd f g) :=
  exists_diagonal_modObj_aux G f g (pbFst f g) (pbSnd f g)
    (Over.OverMorphism.ext pullback.condition)
    (fun a b h₁ h₂ => pb_hom_ext f g a b h₁ h₂) (fun a b h => pb_lift f g a b h)

/-! ### Stability of supports -/

theorem mem_support_comap_aux {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem mem_support_ofIdealTop_comap_aux {A X : Scheme.{u}} (I₀ : Ideal Γ(X, ⊤))
    (f : A ⟶ X) (a : A) : f a ∈ (Scheme.IdealSheafData.ofIdealTop I₀).support ↔
      a ∈ A.zeroLocus (↑(I₀.map f.appTop.hom) : Set Γ(A, ⊤)) := by
  have h1 : f a ∈ (Scheme.IdealSheafData.ofIdealTop I₀).support ↔
      f a ∈ X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop]
  rw [h1]
  have h2 : a ∈ f ⁻¹' X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) ↔ f a ∈ X.zeroLocus (↑I₀ : Set Γ(X, ⊤)) :=
    Iff.rfl
  rw [← h2, Scheme.preimage_zeroLocus]
  have : (↑(I₀.map f.appTop.hom) : Set Γ(A, ⊤)) = ↑(Ideal.span (f.appTop.hom '' ↑I₀)) := rfl
  rw [this, Scheme.zeroLocus_span]
  rfl


theorem support_comap_smul_iff_aux {S₀ : Scheme.{u}} (G : Over S₀) [MonObj G]
    {Z' X : Over S₀} [ModObj G Z'] [ModObj G X] (b : Z' ⟶ X) [IsModHom G b]
    (J : X.left.IdealSheafData)
    (hJ : ∀ p : (G ⊗ X).left, (ModObj.smul (M := G) (X := X)).left p ∈ J.support ↔
      (snd G X).left p ∈ J.support) (p : (G ⊗ Z').left) :
    (ModObj.smul (M := G) (X := Z')).left p ∈ (J.comap b.left).support ↔
      (snd G Z').left p ∈ (J.comap b.left).support := by
  have e1 : (ModObj.smul (M := G) (X := Z')).left ≫ b.left =
      (G ◁ b).left ≫ (ModObj.smul (M := G) (X := X)).left :=
    congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := b))
  have e2 : (snd G Z').left ≫ b.left = (G ◁ b).left ≫ (snd G X).left :=
    congrArg Over.Hom.left (whiskerLeft_snd G b).symm
  rw [mem_support_comap_aux, mem_support_comap_aux]
  have h1 : b.left ((ModObj.smul (M := G) (X := Z')).left p) =
      (ModObj.smul (M := G) (X := X)).left ((G ◁ b).left p) := by
    rw [← Scheme.Hom.comp_apply, e1, Scheme.Hom.comp_apply]
  have h2 : b.left ((snd G Z').left p) = (snd G X).left ((G ◁ b).left p) := by
    rw [← Scheme.Hom.comp_apply, e2, Scheme.Hom.comp_apply]
  rw [h1, h2]
  exact hJ _

/-! ### Boundaries and étale base change -/




/-- The support of an intersection of ideal sheaves is the union of the supports. -/
theorem support_inf_aux {X : Scheme.{u}} (P Q : X.IdealSheafData) :
    (P ⊓ Q).support = P.support ⊔ Q.support := by
  refine le_antisymm ?_ (sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
    (Scheme.IdealSheafData.support_antitone inf_le_right))
  rw [← Scheme.IdealSheafData.support_mul]
  refine Scheme.IdealSheafData.support_antitone ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
  exact Ideal.mul_le_inf

theorem mem_support_inf_iff_aux {X : Scheme.{u}} (P Q : X.IdealSheafData) (x : X) :
    x ∈ (P ⊓ Q).support ↔ x ∈ P.support ∨ x ∈ Q.support := by
  rw [support_inf_aux, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
  rfl

end Helpers_lem_tzn1_qt_slice_torified_compare
