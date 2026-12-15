module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ReesSpectrum
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ReesSpectrum

/-!
# Cobordant blow-ups exist

Let `k` be a field, `sB : B ⟶ Spec k` a `k`-scheme with divisor `D_B`, and `f : W ⟶ B` a log smooth
morphism with boundary `D_W` (`IsLogSmoothOver`). Let `J = K^{1/d}` be a centre on `W`, given by an
ideal sheaf `K` of `W` and a natural number `d` (`IsToroidalCentre`). The cobordant blow-up of `W`
along `J` exists: there are a scheme `W'`, a morphism `σ : W' ⟶ W`, a global section `s` of
`𝒪_{W'}` and an action of `𝔾ₘ = Spec k[T, T⁻¹]` on the `k`-scheme `W'` such that `(W', σ, s)` with
this action is the cobordant blow-up of `W` along `J` (`IsCobordantBlowup`). It is obtained from
the relative spectrum `Spec_W A(J)` of the Rees algebra `A(J)` with its grading action by removing
the vertex `V(A(J)_{>0} · A(J))`, which is stable under the action.

## Main results

* `IsToroidalCentre.exists_isCobordantBlowup`: every centre `K^{1/d}` on a log smooth `B`-scheme
  has a cobordant blow-up.

## Implementation notes

* `IsCobordantBlowup` characterises the cobordant blow-up by its charts over the affine opens of
  `W`, so its existence is a statement: the data `W'`, `σ`, `s` and the action (a
  `CategoryTheory.ModObj` structure on `W'` over `Spec k` through `σ ≫ f ≫ sB`) are
  existentially quantified.
* The complement `W'` of the vertex in `Spec_W A(J)` is the union, over the affine opens `U` of
  `W` and the monomials `g s^{-e}` (`e > 0`) of `A(J)(U)`, of the loci where the corresponding
  section of `Spec_W A(J)` does not vanish. By the localization of the ideals `J_e`, a monomial
  of `A(J)(V)` not vanishing at a point over `U ∩ V` gives a monomial of `A(J)(U)` with the same
  property, so over every affine `U` this union is the complement of the vertex ideal of
  `A(J)(U)`. The action of `𝔾ₘ` multiplies a monomial by a unit, so it preserves `W'`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

section BlowupExistsAux

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP.BlowupExists

open MMP.ReesSpec

section restrict

variable {S : Scheme.{u}} (G : Over S) [MonObj G] {Q X : Over S} (j : Q ⟶ X)
  [IsOpenImmersion j.left] [ModObj G X]

/-- A condition for an open subscheme to be stable: `G` maps points over it into it. -/
private def IsStableRange (j : Q ⟶ X) : Prop :=
  ∀ p : (G ⊗ X).left, (snd G X).left p ∈ Set.range j.left →
    (ModObj.smul (M := G) (X := X)).left p ∈ Set.range j.left

private lemma range_smul_subset (hst : IsStableRange G j) :
    Set.range ((G ◁ j).left ≫ (ModObj.smul (M := G) (X := X)).left) ⊆
      Set.range j.left := by
  rintro _ ⟨p, rfl⟩
  refine hst _ ?_
  have : (snd G X).left ((G ◁ j).left p) = j.left ((snd G Q).left p) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun t => t p) (congrArg Over.Hom.left (whiskerLeft_snd G j))
  exact ⟨_, this.symm⟩

private noncomputable def restrictSmul (hst : IsStableRange G j) : G ⊗ Q ⟶ Q :=
  Over.homMk (IsOpenImmersion.lift j.left ((G ◁ j).left ≫
    (ModObj.smul (M := G) (X := X)).left) (range_smul_subset G j hst)) (by
    have h1 := Over.w j
    have h2 : (ModObj.smul (M := G) (X := X)).left ≫ X.hom = (G ⊗ X).hom :=
      Over.w (ModObj.smul (M := G) (X := X))
    have h3 := Over.w (G ◁ j)
    have h4 := IsOpenImmersion.lift_fac j.left ((G ◁ j).left ≫
      (ModObj.smul (M := G) (X := X)).left) (range_smul_subset G j hst)
    rw [← h1, ← Category.assoc, h4, Category.assoc, h2, h3])

private lemma restrictSmul_comp (hst : IsStableRange G j) :
    restrictSmul G j hst ≫ j =
      (G ◁ j) ≫ (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
  ext1
  exact IsOpenImmersion.lift_fac j.left _ (range_smul_subset G j hst)

/-- The action of `G` on an open subscheme which is stable under `G`. -/
@[instance_reducible] private noncomputable def restrictAction
    (hst : IsStableRange G j) : ModObj G Q where
  smul := restrictSmul G j hst
  one_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    show (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j = (λ_ Q).hom ≫ j
    calc (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j
        = (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ (G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = (𝟙_ _ ◁ j ≫ (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = 𝟙_ _ ◁ j ≫ ((MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ X ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by
          simp
      _ = 𝟙_ _ ◁ j ≫ (λ_ X).hom := by rw [ModObj.one_smul_self G X]
      _ = (λ_ Q).hom ≫ j := leftUnitor_naturality j
  mul_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    show (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j =
      ((α_ G G Q).hom ≫ G ◁ restrictSmul G j hst ≫ restrictSmul G j hst) ≫ j
    calc (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j
        = (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ (G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = ((G ⊗ G) ◁ j ≫ (MonObj.mul : G ⊗ G ⟶ G) ▷ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = (G ⊗ G) ◁ j ≫ ((MonObj.mul : G ⊗ G ⟶ G) ▷ X ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by simp
      _ = (G ⊗ G) ◁ j ≫ ((α_ G G X).hom ≫ G ◁
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by
          rw [ModObj.mul_smul_self G X]
      _ = (α_ G G Q).hom ≫ G ◁ (G ◁ j) ≫ G ◁
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [← Category.assoc, associator_naturality_right]; simp
      _ = (α_ G G Q).hom ≫ G ◁ ((G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          simp
      _ = ((α_ G G Q).hom ≫ G ◁ restrictSmul G j hst ≫
            restrictSmul G j hst) ≫ j := by
          simp only [Category.assoc]
          rw [restrictSmul_comp, ← Category.assoc (G ◁ restrictSmul G j hst),
            ← whiskerLeft_comp, restrictSmul_comp]

end restrict

section transfer

private theorem app_comm_square {X Q P P' : Scheme.{u}} (ιQ : Q ⟶ X) (ιP : P' ⟶ P) (g : P ⟶ X)
    (g' : P' ⟶ Q) (hg : ιP ≫ g = g' ≫ ιQ) (V : X.Opens) (z : Γ(X, V))
    (O : P'.Opens) (h1 : O ≤ ιP ⁻¹ᵁ (g ⁻¹ᵁ V)) (h2 : O ≤ g' ⁻¹ᵁ (ιQ ⁻¹ᵁ V)) :
    P'.presheaf.map (homOfLE h1).op (ιP.app (g ⁻¹ᵁ V) (g.app V z)) =
      P'.presheaf.map (homOfLE h2).op (g'.app (ιQ ⁻¹ᵁ V) (ιQ.app V z)) := by
  have e1 := Scheme.Hom.comp_app ιP g V
  have e2 := Scheme.Hom.comp_app g' ιQ V
  have e3 := Scheme.Hom.congr_app hg V
  rw [e1, e2] at e3
  have e4 : ιP.app (g ⁻¹ᵁ V) (g.app V z) =
      P'.presheaf.map (eqToHom (by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hg])).op
        (g'.app (ιQ ⁻¹ᵁ V) (ιQ.app V z)) := by
    exact congr($(e3) z)
  rw [e4, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem app_restrict_natural {P' P : Scheme.{u}} (ιP : P' ⟶ P) (W O1 : P.Opens) (h : O1 ≤ W)
    (O2 : P'.Opens) (h2 : O2 ≤ ιP ⁻¹ᵁ O1) (h3 : O2 ≤ ιP ⁻¹ᵁ W) (z : Γ(P, W)) :
    P'.presheaf.map (homOfLE h2).op (ιP.app O1 (P.presheaf.map (homOfLE h).op z)) =
      P'.presheaf.map (homOfLE h3).op (ιP.app W z) := by
  have := congr($(Scheme.Hom.naturality ιP (homOfLE h).op) z)
  simp only [CommRingCat.comp_apply] at this
  rw [this, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- Transfer of the equation `a^* y = χ · pr^* y` along a commutative square of morphisms. -/
private theorem transfer_clause {X Q P P' : Scheme.{u}} (ιQ : Q ⟶ X) (ιP : P' ⟶ P) (a : P ⟶ X)
    (a' : P' ⟶ Q) (pr : P ⟶ X) (pr' : P' ⟶ Q) (ha : ιP ≫ a = a' ≫ ιQ)
    (hpr : ιP ≫ pr = pr' ≫ ιQ) (V : X.Opens) (y : Γ(X, V)) (χ : Γ(P, ⊤))
    (H : P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op (a.app V y) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op χ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op
          (pr.app V y)) :
    P'.presheaf.map (homOfLE (inf_le_left : a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ⊓ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ≤
        a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V))).op (a'.app (ιQ ⁻¹ᵁ V) (ιQ.app V y)) =
      P'.presheaf.map (homOfLE (le_top : a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ⊓ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ≤ ⊤)).op
          (ιP.appTop χ) *
        P'.presheaf.map (homOfLE (inf_le_right : a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ⊓ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ≤
          pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V))).op (pr'.app (ιQ ⁻¹ᵁ V) (ιQ.app V y)) := by
  set O : P.Opens := a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V with hO
  set O' : P'.Opens := a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) ⊓ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) with hO'
  have hle : O' ≤ ιP ⁻¹ᵁ O := by
    intro x hx
    have h1 : x ∈ a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) := hx.1
    have h2 : x ∈ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V) := hx.2
    refine ⟨?_, ?_⟩
    · change a (ιP x) ∈ V
      rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply]
      exact h1
    · change pr (ιP x) ∈ V
      rw [← Scheme.Hom.comp_apply, hpr, Scheme.Hom.comp_apply]
      exact h2
  let F : Γ(P, O) →+* Γ(P', O') :=
    (P'.presheaf.map (homOfLE hle).op).hom.comp (ιP.app O).hom
  have HF := congrArg F H
  simp only [map_mul] at HF
  have hA : O' ≤ ιP ⁻¹ᵁ (a ⁻¹ᵁ V) := hle.trans (ιP.preimage_mono inf_le_left)
  have hB : O' ≤ ιP ⁻¹ᵁ (pr ⁻¹ᵁ V) := hle.trans (ιP.preimage_mono inf_le_right)
  have e1 : F (P.presheaf.map (homOfLE (inf_le_left : O ≤ a ⁻¹ᵁ V)).op (a.app V y)) =
      P'.presheaf.map (homOfLE (inf_le_left : O' ≤ a' ⁻¹ᵁ (ιQ ⁻¹ᵁ V))).op
        (a'.app (ιQ ⁻¹ᵁ V) (ιQ.app V y)) := by
    show P'.presheaf.map (homOfLE hle).op (ιP.app O
      (P.presheaf.map (homOfLE (inf_le_left : O ≤ a ⁻¹ᵁ V)).op (a.app V y))) = _
    rw [app_restrict_natural ιP (a ⁻¹ᵁ V) O inf_le_left O' hle hA (a.app V y)]
    exact app_comm_square ιQ ιP a a' ha V y O' hA inf_le_left
  have e2 : F (P.presheaf.map (homOfLE (inf_le_right : O ≤ pr ⁻¹ᵁ V)).op (pr.app V y)) =
      P'.presheaf.map (homOfLE (inf_le_right : O' ≤ pr' ⁻¹ᵁ (ιQ ⁻¹ᵁ V))).op
        (pr'.app (ιQ ⁻¹ᵁ V) (ιQ.app V y)) := by
    show P'.presheaf.map (homOfLE hle).op (ιP.app O
      (P.presheaf.map (homOfLE (inf_le_right : O ≤ pr ⁻¹ᵁ V)).op (pr.app V y))) = _
    rw [app_restrict_natural ιP (pr ⁻¹ᵁ V) O inf_le_right O' hle hB (pr.app V y)]
    exact app_comm_square ιQ ιP pr pr' hpr V y O' hB inf_le_right
  have e3 : F (P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op χ) =
      P'.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op (ιP.appTop χ) := by
    show P'.presheaf.map (homOfLE hle).op (ιP.app O
      (P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op χ)) = _
    exact app_restrict_natural ιP ⊤ O le_top O' hle (le_top) χ
  rw [e1, e2, e3] at HF
  exact HF

private theorem map_map' {P : Scheme.{u}} {a b c : P.Opens} (i : a ⟶ b) (j : b ⟶ c) (z : Γ(P, c)) :
    P.presheaf.map i.op (P.presheaf.map j.op z) = P.presheaf.map (i ≫ j).op z := by
  rw [op_comp, Functor.map_comp]; rfl

private theorem restrict_topIso {X' X : Scheme.{u}} (f : X' ⟶ X) (V : X.Opens)
    (w : Γ(V.toScheme, ⊤)) :
    (f ⁻¹ᵁ V).topIso.hom ((f ∣_ V).appTop w) = f.app V (V.topIso.hom w) := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom, morphismRestrict_appTop]
  have key : ∀ (W : X.Opens) (e : V = W) (w : Γ(X, W)),
      f.app V (X.presheaf.map (eqToHom e).op w) =
        X'.presheaf.map (eqToHom (by subst e; rfl)).op (f.app W w) := by
    intro W e w; subst e; simp
  have := key (V.ι ''ᵁ ⊤) (by simp) w
  refine Eq.trans ?_ this.symm
  exact (map_map' _ _ _).trans rfl

end transfer

section Core

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

/-- The open where the section `θ_U a` of `Spec_Z A(J)` does not vanish. -/
private noncomputable abbrev bo (U : Z.affineOpens) (a : ↥(reesAlg K d U)) : (ySch p K d).Opens :=
  (ySch p K d).basicOpen (θA p K d U a)

private theorem bo_le (U : Z.affineOpens) (a : ↥(reesAlg K d U)) :
    bo p K d U a ≤ yπ p K d ⁻¹ᵁ U.1 :=
  Scheme.basicOpen_le _ _

/-- The monomials of negative degree in `A(U)`. -/
private def negMon (U : Z.affineOpens) : Set ↥(reesAlg K d U) :=
  {a | ∃ (n : ℤ) (r : Γ(Z, U.1)), n < 0 ∧
    (a : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single n r}

/-- The complement of the vertex in `Spec_Z A(J)`. -/
private noncomputable def vertexCompl : (ySch p K d).Opens :=
  ⨆ (U : Z.affineOpens) (a : ↥(reesAlg K d U)) (_ : a ∈ negMon K d U), bo p K d U a

private theorem mem_vertexCompl {y : ySch p K d} :
    y ∈ vertexCompl p K d ↔ ∃ (U : Z.affineOpens) (a : ↥(reesAlg K d U)), a ∈ negMon K d U ∧
      y ∈ bo p K d U a := by
  unfold vertexCompl
  simp only [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨U, a, ha, hy⟩
    exact ⟨U, a, ha, hy⟩
  · rintro ⟨U, a, ha, hy⟩
    exact ⟨U, a, ha, hy⟩

private theorem single_mem_reesAlg {U : Z.affineOpens} (n : ℤ) (r : Γ(Z, U.1)) :
    (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U ↔
      r ∈ (weightedSectionIdeal K d (-n)).ideal U := by
  rw [mem_reesAlg_iff, mem_W_iff]
  refine ⟨fun h => ?_, fun h e => ?_⟩
  · have := h (-n)
    rwa [AddMonoidAlgebra.coeff_single_apply, if_pos (by simp)] at this
  · rw [AddMonoidAlgebra.coeff_single_apply]
    split_ifs with h0
    · have : -n = e := by omega
      rw [← this]
      exact h
    · exact zero_mem _

/-- Negative-degree monomials of `A(V)` which do not vanish at a point over `U ∩ V` give such
monomials of `A(U)`. -/
private theorem transfer_mon {U V : Z.affineOpens} {a : ↥(reesAlg K d V)} (ha : a ∈ negMon K d V)
    {y : ySch p K d} (hy : y ∈ bo p K d V a) (hyU : yπ p K d y ∈ U.1) :
    ∃ a' : ↥(reesAlg K d U), a' ∈ negMon K d U ∧ y ∈ bo p K d U a' := by
  obtain ⟨n, r, hn, har⟩ := ha
  have hyV : yπ p K d y ∈ V.1 := bo_le p K d V a hy
  obtain ⟨h, hDV, hyD⟩ := U.2.exists_basicOpen_le (V := V.1) ⟨yπ p K d y, hyV⟩ hyU
  let D : Z.affineOpens := Z.affineBasicOpen h
  have hDV' : D.1 ≤ V.1 := hDV
  have hDU : D.1 ≤ U.1 := Z.basicOpen_le h
  have hyD' : yπ p K d y ∈ D.1 := hyD
  have hm : (AddMonoidAlgebra.single n r : Γ(Z, V.1)[T;T⁻¹]) ∈ reesAlg K d V := har ▸ a.2
  have haeq : a = ⟨AddMonoidAlgebra.single n r, hm⟩ := Subtype.ext har
  obtain ⟨hm', hlr⟩ := lresA_single K d hDV' n r hm
  set r' : Γ(Z, D.1) := (Z.presheaf.map (homOfLE hDV').op).hom r with hr'
  have hr'I : r' ∈ (weightedSectionIdeal K d (-n)).ideal D := (single_mem_reesAlg K d n r').1 hm'
  obtain ⟨m, i, hi, heq⟩ := ideal_loc (weightedSectionIdeal K d (-n)) h hr'I
  set hD : Γ(Z, D.1) := (Z.presheaf.map (homOfLE (Z.basicOpen_le h)).op).hom h with hhD
  have hmU : (AddMonoidAlgebra.single n i : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U :=
    (single_mem_reesAlg K d n i).2 hi
  refine ⟨⟨AddMonoidAlgebra.single n i, hmU⟩, ⟨n, i, hn, rfl⟩, ?_⟩
  obtain ⟨hmi, hli⟩ := lresA_single K d hDU n i hmU
  have key : lresA K d hDU ⟨AddMonoidAlgebra.single n i, hmU⟩ =
      (algebraMap Γ(Z, D.1) (reesAlg K d D) hD) ^ m * lresA K d hDV' a := by
    apply Subtype.ext
    rw [hli, haeq, hlr]
    show _ = ((AddMonoidAlgebra.single 0 hD : Γ(Z, D.1)[T;T⁻¹]) ^ m *
      AddMonoidAlgebra.single n r')
    have e2 : (AddMonoidAlgebra.single 0 hD : Γ(Z, D.1)[T;T⁻¹]) ^ m =
        AddMonoidAlgebra.single 0 (hD ^ m) := by
      rw [AddMonoidAlgebra.single_pow]; simp
    rw [e2, AddMonoidAlgebra.single_mul_single, zero_add]
    exact (congrArg (AddMonoidAlgebra.single n) heq).symm
  have h1 := θA_natural p K d hDU ⟨AddMonoidAlgebra.single n i, hmU⟩
  have h2 := θA_natural p K d hDV' a
  have h3 := θA_algebraMap p K d D hD
  rw [key, map_mul, map_pow, h3, h2] at h1
  set f : Γ(ySch p K d, yπ p K d ⁻¹ᵁ D.1) := (yπ p K d).app D.1 hD with hf
  have hyf : y ∈ (ySch p K d).basicOpen f := by
    rw [hf, ← Scheme.preimage_basicOpen]
    have : Z.basicOpen hD = D.1 :=
      (Scheme.basicOpen_res Z h (homOfLE (Z.basicOpen_le h)).op).trans
        (inf_idem _)
    rw [this]; exact hyD'
  have hyDa : y ∈ (ySch p K d).basicOpen
      ((ySch p K d).presheaf.map (homOfLE ((yπ p K d).preimage_mono hDV')).op (θA p K d V a)) := by
    rw [Scheme.basicOpen_res]
    exact ⟨hyD', hy⟩
  have hypow : y ∈ (ySch p K d).basicOpen (f ^ m) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero, Scheme.basicOpen_of_isUnit _ isUnit_one]
      exact hyD'
    · rw [Scheme.basicOpen_pow _ _ h0]; exact hyf
  have hyprod : y ∈ (ySch p K d).basicOpen (f ^ m *
      (ySch p K d).presheaf.map (homOfLE ((yπ p K d).preimage_mono hDV')).op (θA p K d V a)) := by
    rw [Scheme.basicOpen_mul]; exact ⟨hypow, hyDa⟩
  rw [h1, Scheme.basicOpen_res] at hyprod
  exact hyprod.2

private theorem coeff_eq_zero_of_mem_span {R : Type*} [CommRing R] {x : R[T;T⁻¹]}
    (hx : x ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) (n : ℤ) (hn : 0 ≤ n) :
    x.coeff n = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    have : (T j : R[T;T⁻¹]) = AddMonoidAlgebra.single j 1 := rfl
    rw [this, AddMonoidAlgebra.coeff_single_apply]
    split_ifs with h0
    · exfalso; have : j < 0 := hj; omega
    · rfl
  · rfl
  · intro a b _ _ ha hb
    show a.coeff n + b.coeff n = 0
    rw [ha, hb, add_zero]
  · intro c a _ ha
    show c * a.coeff n = 0
    rw [ha, mul_zero]

/-- The union of the non-vanishing loci of the negative monomials of `A(U)`. -/
private noncomputable def supMon (U : Z.affineOpens) : (ySch p K d).Opens :=
  ⨆ (m : ↥(reesAlg K d U)) (_ : m ∈ negMon K d U), bo p K d U m

/-- The ideal of sections of `A(U)` whose non-vanishing locus lies in the union of the
non-vanishing loci of the negative monomials. -/
private noncomputable def monIdeal (U : Z.affineOpens) : Ideal ↥(reesAlg K d U) where
  carrier := {x | bo p K d U x ≤ supMon p K d U}
  zero_mem' := by
    show bo p K d U 0 ≤ _
    show (ySch p K d).basicOpen (θA p K d U 0) ≤ _
    rw [map_zero, Scheme.basicOpen_zero]
    exact bot_le
  add_mem' := by
    intro x y hx hy
    have hx' : bo p K d U x ≤ supMon p K d U := hx
    have hy' : bo p K d U y ≤ supMon p K d U := hy
    refine le_trans ?_ (sup_le hx' hy')
    show (ySch p K d).basicOpen (θA p K d U (x + y)) ≤ _
    rw [map_add]
    exact Scheme.basicOpen_add_le _ _ _
  smul_mem' := by
    intro c x hx
    have hx' : bo p K d U x ≤ supMon p K d U := hx
    refine le_trans ?_ hx'
    show (ySch p K d).basicOpen (θA p K d U (c * x)) ≤ _
    rw [map_mul, Scheme.basicOpen_mul]
    exact inf_le_right

private theorem mon_mem_monIdeal (U : Z.affineOpens) {m : ↥(reesAlg K d U)}
    (hm : m ∈ negMon K d U) :
    m ∈ monIdeal p K d U := by
  show bo p K d U m ≤ supMon p K d U
  exact le_iSup₂_of_le m hm le_rfl

/-- If `a` is in the vertex ideal and does not vanish at `y`, some negative monomial does not
vanish at `y`. -/
private theorem exists_mon_of_vertex {U : Z.affineOpens} {a : ↥(reesAlg K d U)}
    (ha : (a : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U) {y : ySch p K d}
    (hy : y ∈ bo p K d U a) : ∃ m ∈ negMon K d U, y ∈ bo p K d U m := by
  let N : Submodule Γ(Z, U.1) Γ(Z, U.1)[T;T⁻¹] :=
    { carrier := {x | ∃ hx : x ∈ reesAlg K d U, (⟨x, hx⟩ : ↥(reesAlg K d U)) ∈ monIdeal p K d U}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, ?_⟩
        have e : (⟨x + y, add_mem hx hy⟩ : ↥(reesAlg K d U)) = ⟨x, hx⟩ + ⟨y, hy⟩ :=
          Subtype.ext rfl
        rw [e]
        exact (monIdeal p K d U).add_mem hx' hy'
      zero_mem' := by
        refine ⟨zero_mem _, ?_⟩
        have e : (⟨0, zero_mem _⟩ : ↥(reesAlg K d U)) = 0 := Subtype.ext rfl
        rw [e]
        exact (monIdeal p K d U).zero_mem
      smul_mem' := by
        rintro c x ⟨hx, hx'⟩
        refine ⟨Subalgebra.smul_mem _ hx c, ?_⟩
        have : (⟨c • x, Subalgebra.smul_mem _ hx c⟩ : ↥(reesAlg K d U)) =
            algebraMap Γ(Z, U.1) (reesAlg K d U) c * ⟨x, hx⟩ :=
          Subtype.ext (by simp [Algebra.smul_def])
        rw [this]
        exact (monIdeal p K d U).mul_mem_left _ hx' }
  have hle : weightedReesVertexIdeal K d U ≤ N := by
    unfold weightedReesVertexIdeal
    rw [Submodule.mul_le]
    intro m hm b hb
    obtain ⟨hmA, hmS⟩ := hm
    have hmA' : m ∈ reesAlg K d U := (mem_reesAlg_iff K d U m).2 hmA
    have hbA' : b ∈ reesAlg K d U := (mem_reesAlg_iff K d U b).2 hb
    refine ⟨mul_mem hmA' hbA', ?_⟩
    have hmI : (⟨m, hmA'⟩ : ↥(reesAlg K d U)) ∈ monIdeal p K d U := by
      have hsum : (⟨m, hmA'⟩ : ↥(reesAlg K d U)) = ∑ n ∈ m.coeff.support,
          (⟨AddMonoidAlgebra.single n (m.coeff n), reesAlg_graded K d U m hmA' n⟩ :
            ↥(reesAlg K d U)) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finset_sum]
        exact (AddMonoidAlgebra.sum_single m).symm
      rw [hsum]
      refine Ideal.sum_mem _ fun n hn => ?_
      refine mon_mem_monIdeal p K d U ⟨n, m.coeff n, ?_, rfl⟩
      by_contra hneg
      have : m.coeff n = 0 := coeff_eq_zero_of_mem_span hmS n (not_lt.1 hneg)
      exact (Finsupp.mem_support_iff.1 hn) this
    have e : (⟨m * b, mul_mem hmA' hbA'⟩ : ↥(reesAlg K d U)) = ⟨m, hmA'⟩ * ⟨b, hbA'⟩ :=
      Subtype.ext rfl
    rw [e]
    exact Ideal.mul_mem_right (⟨b, hbA'⟩ : ↥(reesAlg K d U)) (monIdeal p K d U) hmI
  obtain ⟨hx, hxI⟩ := hle ha
  have e : (⟨(a : Γ(Z, U.1)[T;T⁻¹]), hx⟩ : ↥(reesAlg K d U)) = a := Subtype.ext rfl
  rw [e] at hxI
  have hxI' : bo p K d U a ≤ supMon p K d U := hxI
  have hy' : y ∈ supMon p K d U := hxI' hy
  unfold supMon at hy'
  simp only [TopologicalSpace.Opens.mem_iSup] at hy'
  obtain ⟨m, hm, hym⟩ := hy'
  exact ⟨m, hm, hym⟩

private theorem mon_mem_vertex {U : Z.affineOpens} {m : ↥(reesAlg K d U)} (hm : m ∈ negMon K d U) :
    (m : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U := by
  obtain ⟨n, r, hn, hmr⟩ := hm
  have hmW : (m : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesAlgebra K d U :=
    (mem_reesAlg_iff K d U m).1 m.2
  have hspan : (m : Γ(Z, U.1)[T;T⁻¹]) ∈ Submodule.span Γ(Z, U.1) (T '' Set.Iio (0 : ℤ)) := by
    rw [hmr]
    have : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) = r • T n := by
      rw [Algebra.smul_def]
      show _ = (AddMonoidAlgebra.single 0 r) * AddMonoidAlgebra.single n 1
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  have h1 : (1 : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := W_one K d U
  have := Submodule.mul_mem_mul (show (m : Γ(Z, U.1)[T;T⁻¹]) ∈
    weightedReesAlgebra K d U ⊓ Submodule.span Γ(Z, U.1) (T '' Set.Iio 0) from ⟨hmW, hspan⟩) h1
  rwa [mul_one] at this

/-- Over an affine open `U`, the complement of the vertex is the union of the non-vanishing loci
of the sections in the vertex ideal. -/
private theorem mem_vertexCompl_and_iff (U : Z.affineOpens) (y : ySch p K d) :
    (y ∈ vertexCompl p K d ∧ yπ p K d y ∈ U.1) ↔
      ∃ a : ↥(reesAlg K d U), (a : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U ∧
        y ∈ bo p K d U a := by
  constructor
  · rintro ⟨hy, hyU⟩
    obtain ⟨V, a, ha, hyV⟩ := (mem_vertexCompl p K d).1 hy
    obtain ⟨m, hm, hym⟩ := transfer_mon p K d ha hyV hyU
    exact ⟨m, mon_mem_vertex K d hm, hym⟩
  · rintro ⟨a, ha, hy⟩
    obtain ⟨m, hm, hym⟩ := exists_mon_of_vertex p K d ha hy
    exact ⟨(mem_vertexCompl p K d).2 ⟨U, m, hm, hym⟩, bo_le p K d U a hy⟩

end Core

section Final

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

attribute [local instance] reesModObj

/-- The action sends a point over `V` where the monomial `m` does not vanish to such a point. -/
private theorem smul_iff_of_mon {V : Z.affineOpens} {m : ↥(reesAlg K d V)} (hm : m ∈ negMon K d V)
    (pt : (gmOver k ⊗ reesOver p K d).left)
    (h1 : smulMor p K d pt ∈ yπ p K d ⁻¹ᵁ V.1)
    (h2 : (snd (gmOver k) (reesOver p K d)).left pt ∈ yπ p K d ⁻¹ᵁ V.1) :
    smulMor p K d pt ∈ bo p K d V m ↔ (snd (gmOver k) (reesOver p K d)).left pt ∈ bo p K d V m := by
  obtain ⟨n, r, hn, hmr⟩ := hm
  set O : (gmOver k ⊗ reesOver p K d).left.Opens :=
    smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ V.1) ⊓ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ V.1)
    with hO
  have hm' : (AddMonoidAlgebra.single (-(-n)) r : Γ(Z, V.1)[T;T⁻¹]) ∈ reesAlg K d V := by
    rw [neg_neg, ← hmr]; exact m.2
  have hθ : θA p K d V ⟨AddMonoidAlgebra.single (-(-n)) r, hm'⟩ = θA p K d V m :=
    congrArg _ (Subtype.ext (by
      show AddMonoidAlgebra.single (-(-n)) r = (m : Γ(Z, V.1)[T;T⁻¹])
      rw [hmr, neg_neg]))
  have hO1 : O ≤ smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ V.1) := fun x hx => hx.1
  have hO2 : O ≤ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ V.1) := fun x hx => hx.2
  have key := restrict_clause p K d V (-n) r hm' O hO1 hO2
  rw [hθ] at key
  have hχ : IsUnit ((gmOver k ⊗ reesOver p K d).left.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        ((fst (gmOver k) (reesOver p K d)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-n))))) := by
    refine IsUnit.map ((gmOver k ⊗ reesOver p K d).left.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom ?_
    refine IsUnit.map ((fst (gmOver k) (reesOver p K d)).left.appTop).hom ?_
    exact (LaurentPolynomial.isUnit_T _).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom
  have hb := congrArg (gmOver k ⊗ reesOver p K d).left.basicOpen key
  have hL : (gmOver k ⊗ reesOver p K d).left.basicOpen
      ((smulMor p K d).appLE (yπ p K d ⁻¹ᵁ V.1) O hO1 (θA p K d V m)) =
      O ⊓ smulMor p K d ⁻¹ᵁ bo p K d V m := by
    show (gmOver k ⊗ reesOver p K d).left.basicOpen ((gmOver k ⊗ reesOver p K d).left.presheaf.map
      (homOfLE hO1).op ((smulMor p K d).app _ (θA p K d V m))) = _
    rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen]
  have hR : (gmOver k ⊗ reesOver p K d).left.basicOpen
      ((gmOver k ⊗ reesOver p K d).left.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        ((fst (gmOver k) (reesOver p K d)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-n)))) *
      @id Γ((gmOver k ⊗ reesOver p K d).left, O)
        ((snd (gmOver k) (reesOver p K d)).left.appLE (yπ p K d ⁻¹ᵁ V.1) O hO2
        (θA p K d V m))) = O ⊓ (O ⊓ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ bo p K d V m) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hχ]
    congr 1
    show (gmOver k ⊗ reesOver p K d).left.basicOpen ((gmOver k ⊗ reesOver p K d).left.presheaf.map
      (homOfLE hO2).op (((snd (gmOver k) (reesOver p K d)).left).app _ (θA p K d V m))) = _
    rw [Scheme.basicOpen_res]
    exact congrArg (O ⊓ ·) (Scheme.preimage_basicOpen (snd (gmOver k) (reesOver p K d)).left _).symm
  rw [hL, hR] at hb
  have hO' : pt ∈ O := ⟨h1, h2⟩
  constructor
  · intro h
    have : pt ∈ O ⊓ smulMor p K d ⁻¹ᵁ bo p K d V m := ⟨hO', h⟩
    rw [hb] at this
    exact this.2.2
  · intro h
    have : pt ∈ O ⊓ (O ⊓ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ bo p K d V m) := ⟨hO', hO', h⟩
    rw [← hb] at this
    exact this.2

/-- The cobordant blow-up, as an object over `Spec k`. -/
private noncomputable abbrev qOver : Over (Spec (.of k)) :=
  Over.mk (((vertexCompl p K d).ι ≫ yπ p K d) ≫ p)

private noncomputable def jQ : qOver p K d ⟶ reesOver p K d :=
  Over.homMk (vertexCompl p K d).ι (Category.assoc _ _ _).symm

private instance jQ_isOpenImmersion : IsOpenImmersion (jQ p K d).left :=
  inferInstanceAs (IsOpenImmersion (vertexCompl p K d).ι)

/-- The complement of the vertex is stable under the action of `𝔾ₘ`. -/
private theorem stable_vertexCompl : IsStableRange (gmOver k) (jQ p K d) := by
  intro pt hpt
  have hy : (snd (gmOver k) (reesOver p K d)).left pt ∈ vertexCompl p K d := by
    obtain ⟨q, hq⟩ := hpt
    rw [← hq]; exact q.2
  obtain ⟨V, m, hm, hym⟩ := (mem_vertexCompl p K d).1 hy
  have h2 : (snd (gmOver k) (reesOver p K d)).left pt ∈ yπ p K d ⁻¹ᵁ V.1 := bo_le p K d V m hym
  have e : smulMor p K d ≫ yπ p K d = (snd (gmOver k) (reesOver p K d)).left ≫ yπ p K d :=
    actMorU_comp_π p K d _ _
  have h1 : smulMor p K d pt ∈ yπ p K d ⁻¹ᵁ V.1 := by
    show yπ p K d (smulMor p K d pt) ∈ V.1
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]; exact h2
  have hs : smulMor p K d pt ∈ vertexCompl p K d :=
    (mem_vertexCompl p K d).2 ⟨V, m, hm, (smul_iff_of_mon p K d hm pt h1 h2).2 hym⟩
  exact ⟨⟨_, hs⟩, rfl⟩

private theorem bo_eq_image (U : Z.affineOpens) (a : ↥(reesAlg K d U)) :
    bo p K d U a = (yπ p K d ⁻¹ᵁ U.1).ι ''ᵁ ((yπ p K d ⁻¹ᵁ U.1).toScheme).basicOpen
      ((jU p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a)) := by
  rw [Scheme.Opens.ι_image_basicOpen]
  have h := jU_topIso p K d U a
  rw [Scheme.Opens.topIso_hom] at h
  show (ySch p K d).basicOpen (θA p K d U a) = _
  rw [← h]
  exact Scheme.basicOpen_res_eq _ _ _

private theorem mem_basicOpen_chart_iff (U : Z.affineOpens) (a : ↥(reesAlg K d U))
    (w : (yπ p K d ⁻¹ᵁ U.1).toScheme) :
    jU p K d U w ∈ (Spec (.of (reesAlg K d U))).basicOpen
      ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a) ↔ (yπ p K d ⁻¹ᵁ U.1).ι w ∈ bo p K d U a := by
  rw [bo_eq_image]
  have : jU p K d U w ∈ (Spec (.of (reesAlg K d U))).basicOpen
      ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a) ↔
      w ∈ ((yπ p K d ⁻¹ᵁ U.1).toScheme).basicOpen
      ((jU p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a)) := by
    have h := Scheme.preimage_basicOpen (jU p K d U) (U := ⊤)
      ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a)
    exact SetLike.ext_iff.1 h w
  rw [this]
  exact ((yπ p K d ⁻¹ᵁ U.1).ι.isOpenEmbedding.injective.mem_set_image).symm

/-- The chart of the blow-up over `U`. -/
private noncomputable def chart (U : Z.affineOpens) :
    ((vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of (reesAlg K d U)) :=
  ((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) ≫ jU p K d U

private instance chart_isOpenImmersion (U : Z.affineOpens) : IsOpenImmersion (chart p K d U) := by
  unfold chart; infer_instance

private theorem chart_range (U : Z.affineOpens) :
    ((chart p K d U).opensRange : Set (Spec (.of (reesAlg K d U)))) =
      ((Spec (.of (reesAlg K d U))).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv ''
          {x | (x : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U}))ᶜ := by
  have hι : ∀ q : ((vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1).toScheme,
      (yπ p K d ⁻¹ᵁ U.1).ι (((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) q) =
        (vertexCompl p K d).ι (((vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1).ι q) := by
    intro q
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  ext z
  rw [Set.mem_compl_iff, Scheme.mem_zeroLocus_iff]
  push Not
  constructor
  · intro hz
    obtain ⟨q, rfl⟩ := hz
    set w := ((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) q with hw
    have hyO : (yπ p K d ⁻¹ᵁ U.1).ι w ∈ vertexCompl p K d := by
      rw [hι]; exact (((vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1).ι q).2
    have hyU : yπ p K d ((yπ p K d ⁻¹ᵁ U.1).ι w) ∈ U.1 := w.2
    obtain ⟨a, ha, hya⟩ := (mem_vertexCompl_and_iff p K d U _).1 ⟨hyO, hyU⟩
    exact ⟨(Scheme.ΓSpecIso (.of (reesAlg K d U))).inv a, ⟨a, ha, rfl⟩,
      (mem_basicOpen_chart_iff p K d U a w).2 hya⟩
  · rintro ⟨f, ⟨a, ha, rfl⟩, hz⟩
    obtain ⟨w, hw⟩ : ∃ w, jU p K d U w = z :=
      ⟨(inv (jU p K d U)) z, by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    rw [← hw] at hz
    have hya := (mem_basicOpen_chart_iff p K d U a w).1 hz
    have hyO : (yπ p K d ⁻¹ᵁ U.1).ι w ∈ vertexCompl p K d :=
      ((mem_vertexCompl_and_iff p K d U _).2 ⟨a, ha, hya⟩).1
    have hmem : (yπ p K d ⁻¹ᵁ U.1).ι w ∈ Set.range (vertexCompl p K d).ι := by
      rw [Scheme.Opens.range_ι]; exact hyO
    obtain ⟨q', hq'⟩ := hmem
    have hq'V : q' ∈ (vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1 := by
      show (vertexCompl p K d).ι q' ∈ yπ p K d ⁻¹ᵁ U.1
      rw [hq']; exact (w.2 : _)
    refine ⟨⟨q', hq'V⟩, ?_⟩
    have : ((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) ⟨q', hq'V⟩ = w := by
      exact (yπ p K d ⁻¹ᵁ U.1).ι.isOpenEmbedding.injective ((hι ⟨q', hq'V⟩).trans hq')
    show jU p K d U (((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) ⟨q', hq'V⟩) = z
    rw [this, hw]

private theorem chart_comp (U : Z.affineOpens) :
    (((vertexCompl p K d).ι ≫ yπ p K d) ∣_ U.1) ≫ U.2.isoSpec.hom = chart p K d U ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U.1) (reesAlg K d U))) := by
  have e1 := congrArg (· ≫ U.2.isoSpec.hom)
    (morphismRestrict_comp (vertexCompl p K d).ι (yπ p K d) U.1)
  have e2 := congrArg (((vertexCompl p K d).ι ∣_ yπ p K d ⁻¹ᵁ U.1) ≫ ·) (jU_comp p K d U)
  exact e1.trans ((Category.assoc _ _ _).trans (e2.trans (Category.assoc _ _ _).symm))

private theorem chart_s (U : Z.affineOpens) :
    ∃ x : ↥(reesAlg K d U), (x : Γ(Z, U.1)[T;T⁻¹]) = T 1 ∧
      (chart p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv x) =
        ((vertexCompl p K d).ι ⁻¹ᵁ yπ p K d ⁻¹ᵁ U.1).ι.appTop
          ((vertexCompl p K d).ι.appTop (sY p K d)) := by
  obtain ⟨x, hx1, hx2⟩ := sY_spec p K d U
  refine ⟨x, hx1, ?_⟩
  have h := congrArg (fun f => f.appTop (sY p K d)) (morphismRestrict_ι (vertexCompl p K d).ι
    (yπ p K d ⁻¹ᵁ U.1))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  unfold chart
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx2]
  exact h

private theorem isCobordantBlowup_vertexCompl :
    letI : ModObj (gmOver k) (qOver p K d) :=
      restrictAction (gmOver k) (jQ p K d) (stable_vertexCompl p K d)
    IsCobordantBlowup p K d ((vertexCompl p K d).ι ≫ yπ p K d)
      ((vertexCompl p K d).ι.appTop (sY p K d)) := by
  letI : ModObj (gmOver k) (qOver p K d) :=
    restrictAction (gmOver k) (jQ p K d) (stable_vertexCompl p K d)
  refine { smul_comp := ?_, exists_chart := ?_ }
  · have h1 : (restrictSmul (gmOver k) (jQ p K d) (stable_vertexCompl p K d)).left ≫
        (vertexCompl p K d).ι =
        (gmOver k ◁ jQ p K d).left ≫ smulMor p K d :=
      congrArg Over.Hom.left (restrictSmul_comp (gmOver k) (jQ p K d) (stable_vertexCompl p K d))
    have h2 : (gmOver k ◁ jQ p K d).left ≫ (snd (gmOver k) (reesOver p K d)).left =
        (snd (gmOver k) (qOver p K d)).left ≫ (vertexCompl p K d).ι :=
      congrArg Over.Hom.left (whiskerLeft_snd (gmOver k) (jQ p K d))
    have e : smulMor p K d ≫ yπ p K d = (snd (gmOver k) (reesOver p K d)).left ≫ yπ p K d :=
      actMorU_comp_π p K d _ _
    show (restrictSmul (gmOver k) (jQ p K d) (stable_vertexCompl p K d)).left ≫
        ((vertexCompl p K d).ι ≫ yπ p K d) =
      (snd (gmOver k) (qOver p K d)).left ≫ ((vertexCompl p K d).ι ≫ yπ p K d)
    rw [← Category.assoc, h1, Category.assoc, e, ← Category.assoc, h2, Category.assoc]
  · intro U A
    refine ⟨chart p K d U, chart_isOpenImmersion p K d U, ?_, ?_, ?_, ?_⟩
    · exact chart_range p K d U
    · exact chart_comp p K d U
    · exact chart_s p K d U
    · intro e g x hx a pr χ y O
      have hx' : (x : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single (-e) g := by
        rw [hx, single_eq_C_mul_T]
      have hm : (AddMonoidAlgebra.single (-e) g : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U := hx' ▸ x.2
      have hxeq : x = ⟨AddMonoidAlgebra.single (-e) g, hm⟩ := Subtype.ext hx'
      have h1 : (restrictSmul (gmOver k) (jQ p K d) (stable_vertexCompl p K d)).left ≫
          (vertexCompl p K d).ι =
          (gmOver k ◁ jQ p K d).left ≫ smulMor p K d :=
        congrArg Over.Hom.left (restrictSmul_comp (gmOver k) (jQ p K d) (stable_vertexCompl p K d))
      have h2 : (gmOver k ◁ jQ p K d).left ≫ (snd (gmOver k) (reesOver p K d)).left =
          (snd (gmOver k) (qOver p K d)).left ≫ (vertexCompl p K d).ι :=
        congrArg Over.Hom.left (whiskerLeft_snd (gmOver k) (jQ p K d))
      have h3 : (gmOver k ◁ jQ p K d).left ≫ (fst (gmOver k) (reesOver p K d)).left =
          (fst (gmOver k) (qOver p K d)).left :=
        congrArg Over.Hom.left (whiskerLeft_fst (gmOver k) (jQ p K d))
      have hχ : (gmOver k ◁ jQ p K d).left.appTop ((fst (gmOver k) (reesOver p K d)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) = χ := by
        have := congrArg (fun f => f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) h3
        rw [Scheme.Hom.comp_appTop] at this
        exact this
      have hy : y = (vertexCompl p K d).ι.app (yπ p K d ⁻¹ᵁ U.1) (θA p K d U x) := by
        show (((vertexCompl p K d).ι ≫ yπ p K d) ⁻¹ᵁ U.1).topIso.hom
          ((chart p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv x)) = _
        unfold chart
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        refine (restrict_topIso (vertexCompl p K d).ι (yπ p K d ⁻¹ᵁ U.1) _).trans ?_
        rw [jU_topIso]
      have H : (gmOver k ⊗ reesOver p K d).left.presheaf.map
            (homOfLE (inf_le_left : smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ⊓
              (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ≤ _)).op
            ((smulMor p K d).app (yπ p K d ⁻¹ᵁ U.1) (θA p K d U x)) =
          (gmOver k ⊗ reesOver p K d).left.presheaf.map
            (homOfLE (le_top : smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ⊓
              (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ≤ ⊤)).op
            ((fst (gmOver k) (reesOver p K d)).left.appTop
              ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) *
          (gmOver k ⊗ reesOver p K d).left.presheaf.map
            (homOfLE (inf_le_right : smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ⊓
              (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ≤ _)).op
            (((snd (gmOver k) (reesOver p K d)).left).app (yπ p K d ⁻¹ᵁ U.1) (θA p K d U x)) := by
        have H := restrict_clause p K d U e g hm
          (smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) ⊓
            (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) inf_le_left inf_le_right
        rw [← hxeq] at H
        exact H
      have key := transfer_clause (vertexCompl p K d).ι (gmOver k ◁ jQ p K d).left (smulMor p K d)
        (restrictSmul (gmOver k) (jQ p K d) (stable_vertexCompl p K d)).left
        (snd (gmOver k) (reesOver p K d)).left (snd (gmOver k) (qOver p K d)).left h1.symm h2
        (yπ p K d ⁻¹ᵁ U.1) (θA p K d U x) _ H
      rw [hy, ← hχ]
      exact key

/-- The cobordant blow-up of `Z` along `K^{1/d}` exists. -/
private theorem exists_blowup :
    ∃ (W' : Scheme.{u}) (σ : W' ⟶ Z) (s : Γ(W', ⊤))
      (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))),
      IsCobordantBlowup p K d σ s :=
  ⟨(vertexCompl p K d).toScheme, (vertexCompl p K d).ι ≫ yπ p K d,
    (vertexCompl p K d).ι.appTop (sY p K d),
    restrictAction (gmOver k) (jQ p K d) (stable_vertexCompl p K d),
    isCobordantBlowup_vertexCompl p K d⟩

end Final

end MMP.BlowupExists

end BlowupExistsAux

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Cobordant blow-ups exist.** Let `J = K^{1/d}` be a centre on a log smooth `B`-scheme
`(W, D_W, f)`. Then there are a scheme `W'`, a morphism `σ : W' ⟶ W`, a global section `s` of
`𝒪_{W'}` and an action of `𝔾ₘ` on the `k`-scheme `W'` (over `Spec k` through `σ ≫ f ≫ sB`)
forming the cobordant blow-up of `W` along `J`, with exceptional coordinate `s`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined_blowup_exists"]
public theorem IsToroidalCentre.exists_isCobordantBlowup {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) :
    ∃ (W' : Scheme.{u}) (σ : W' ⟶ W) (s : Γ(W', ⊤))
      (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))),
      IsCobordantBlowup (f ≫ sB) K d σ s :=
  MMP.BlowupExists.exists_blowup (f ≫ sB) K d

end MMP

end
