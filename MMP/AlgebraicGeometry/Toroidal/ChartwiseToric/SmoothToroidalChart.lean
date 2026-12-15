module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Defs
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.PreimageComponents
public import MMP.AlgebraicGeometry.Toric.Boundary.Subcone
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularStalk

/-!
# Chartwise toric morphisms give smooth toroidal charts

Let `k` be a field, `s_B : B → Spec k` a scheme over `k` with a divisor `D_B`, `f : Y → B` a
morphism, `D_Y` a divisor on `Y` and `ρ : X → Y` a morphism from a normal variety `X` which is
chartwise toric over `(f, D_Y, D_B)` (`IsChartwiseToric`). Write `ρ⁻¹(Supp D_Y)_red` for the
reduced divisor on `X` whose components are the prime divisors that are irreducible components of
`ρ⁻¹(Supp D_Y)` (`Mori.preimageDivisor`), `Supp D_Y` being the support of `D_Y`. Then every closed
point of `X` has a toroidal chart of `f ∘ ρ` with respect to `(ρ⁻¹(Supp D_Y)_red, D_B)`
(`ToroidalChart`) whose cone is smooth (`PointedCone.IsSmooth`).

## Main results

* `IsChartwiseToric.exists_toroidalChart_isSmooth`: every closed point of a normal variety `X`
  chartwise toric over `(f, D_Y, D_B)` has a toroidal chart of `f ∘ ρ` with respect to
  `(ρ⁻¹(Supp D_Y)_red, D_B)` whose cone is smooth.

## Implementation notes

* The hypotheses on `X` are that it is normal and a variety over `k` through `ρ ≫ f ≫ s_B`; the
  theorem `IsChartwiseToric.exists_toroidalChart_isSmooth` does not require `(B, D_B)` to be an snc
  pair, `Y` to be a normal variety or `D_Y` to be reduced: a toroidal chart of `f ∘ ρ` at a closed
  point `x` is built from a toroidal chart of `f` at `ρ(x)` given by `IsChartwiseToric`, and uses
  no further property of `B`, `Y` or `D_Y`.
* The divisor `ρ⁻¹(Supp D_Y)_red` is `Mori.preimageDivisor ρ D_Y.supp`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Aux

open TopologicalSpace

/-- A smooth cone is rational polyhedral. -/
private lemma isRationalPolyhedral_of_isSmooth {N : Type*} [AddCommGroup N]
    {τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hτ : PointedCone.IsSmooth τ) :
    PointedCone.IsRationalPolyhedral τ := by
  classical
  obtain ⟨n, b, r, -, rfl⟩ := hτ
  refine ⟨(Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)).image b, ?_⟩
  congr 1
  ext v
  simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
      y ∈ T := by
    intro y hy
    have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
    have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
    obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
    refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
    rintro T' ⟨hT'i, hT'Z⟩ htT'
    obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
    have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
    exact hT't'.trans this
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := by
      have : closure T ⊆ T := hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
      exact closure_subset_iff_isClosed.mp this
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X) with he
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
    · rw [hcoeff]
      show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hT
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hyT

/-- The base change `T ×_A V → S ×_A V` of `j : T ⟶ S`, when `gT = j ≫ π`. -/
private noncomputable def baseChangeLeft {T S A V : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) : pullback gT ν ⟶ pullback π ν :=
  pullback.lift (pullback.fst gT ν ≫ j) (pullback.snd gT ν) (by
    subst hg
    rw [Category.assoc]
    exact pullback.condition)

private lemma baseChangeLeft_fst {T S A V : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) :
    baseChangeLeft j π ν gT hg ≫ pullback.fst π ν = pullback.fst gT ν ≫ j :=
  pullback.lift_fst _ _ _

private lemma baseChangeLeft_snd {T S A V : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) :
    baseChangeLeft j π ν gT hg ≫ pullback.snd π ν = pullback.snd gT ν :=
  pullback.lift_snd _ _ _

private lemma isPullback_baseChangeLeft {T S A V : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) :
    IsPullback (baseChangeLeft j π ν gT hg) (pullback.fst gT ν) (pullback.fst π ν) j := by
  refine IsPullback.of_right (h₁₂ := pullback.snd π ν) (v₁₂ := pullback.fst π ν) (v₁₃ := ν)
    (h₂₂ := π) ?_ ?_ ?_
  · rw [baseChangeLeft_snd]
    subst hg
    exact (IsPullback.of_hasPullback (j ≫ π) ν).flip
  · exact baseChangeLeft_fst j π ν gT hg
  · exact (IsPullback.of_hasPullback π ν).flip

/-- The base change of `c : W ⟶ S ×_A V` along `T ⟶ S`, as a morphism to `T ×_A V`. -/
private noncomputable def liftPullback {T S A V W : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν) :
    pullback j (c ≫ pullback.fst π ν) ⟶ pullback gT ν :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c ≫ pullback.snd π ν) (by
    subst hg
    have h1 := pullback.condition (f := j) (g := c ≫ pullback.fst π ν)
    have h2 := pullback.condition (f := π) (g := ν)
    calc pullback.fst j (c ≫ pullback.fst π ν) ≫ j ≫ π
        = (pullback.fst j (c ≫ pullback.fst π ν) ≫ j) ≫ π := by rw [Category.assoc]
      _ = (pullback.snd j (c ≫ pullback.fst π ν) ≫ c ≫ pullback.fst π ν) ≫ π := by rw [h1]
      _ = pullback.snd j (c ≫ pullback.fst π ν) ≫ c ≫ pullback.fst π ν ≫ π := by
          simp only [Category.assoc]
      _ = _ := by rw [h2]; simp only [Category.assoc])

@[reassoc]
private lemma liftPullback_fst {T S A V W : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν) :
    liftPullback j π ν gT hg c ≫ pullback.fst gT ν = pullback.fst j (c ≫ pullback.fst π ν) :=
  pullback.lift_fst _ _ _

private lemma liftPullback_snd {T S A V W : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν) :
    liftPullback j π ν gT hg c ≫ pullback.snd gT ν =
      pullback.snd j (c ≫ pullback.fst π ν) ≫ c ≫ pullback.snd π ν :=
  pullback.lift_snd _ _ _

private lemma etale_liftPullback {T S A V W : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν) [Etale c] :
    Etale (liftPullback j π ν gT hg c) := by
  have hL : IsPullback (liftPullback j π ν gT hg c) (pullback.snd j (c ≫ pullback.fst π ν))
      (baseChangeLeft j π ν gT hg) c := by
    refine IsPullback.of_right (h₁₂ := pullback.fst gT ν) (v₁₂ := baseChangeLeft j π ν gT hg)
      (v₁₃ := j) (h₂₂ := pullback.fst π ν) ?_ ?_ (isPullback_baseChangeLeft j π ν gT hg).flip
    · rw [liftPullback_fst]
      exact IsPullback.of_hasPullback j (c ≫ pullback.fst π ν)
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, baseChangeLeft_fst, liftPullback_fst_assoc]
        exact pullback.condition
      · rw [Category.assoc, Category.assoc, baseChangeLeft_snd, liftPullback_snd]
  exact MorphismProperty.of_isPullback (P := @Etale) hL.flip ‹_›

/-- Let `θ : X ×_Y W ≅ X' ×_S W` be an isomorphism over `W` and `ι : X_τ ⟶ X'` an open immersion.
Then `X_τ ×_S W` is an open subscheme of `X ×_Y W`, over `W`, containing every point whose image in
`X'` lies in `ι(X_τ)`. -/
private lemma exists_isOpenImmersion_pullback_iso {X Y S X' Xτ W : Scheme.{u}} (ρ : X ⟶ Y)
    (g : W ⟶ Y) (ρ' : X' ⟶ S) (h : W ⟶ S) (θ : pullback ρ g ≅ pullback ρ' h)
    (hθ : θ.hom ≫ pullback.snd ρ' h = pullback.snd ρ g) (ι : Xτ ⟶ X') [IsOpenImmersion ι] :
    ∃ u : pullback (ι ≫ ρ') h ⟶ pullback ρ g, IsOpenImmersion u ∧
      u ≫ pullback.snd ρ g = pullback.snd (ι ≫ ρ') h ∧
      ∀ y : ↥(pullback ρ g), (θ.hom ≫ pullback.fst ρ' h).base y ∈ Set.range ι.base →
        y ∈ Set.range u.base := by
  let Z := pullback (ι ≫ ρ') h
  let ζ : Z ⟶ Xτ := pullback.fst (ι ≫ ρ') h
  let m : Z ⟶ pullback ρ' h :=
    pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hm1 : m ≫ pullback.fst ρ' h = ζ ≫ ι := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd ρ' h = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback ζ m ι (pullback.fst ρ' h) := by
    refine (IsPullback.of_right (h₁₁ := m) (h₁₂ := pullback.snd ρ' h)
      (v₁₁ := pullback.fst (ι ≫ ρ') h) (v₁₂ := pullback.fst ρ' h) (v₁₃ := h)
      (h₂₁ := ι) (h₂₂ := ρ') ?_ ?_ ?_).flip
    · rw [hm2]
      exact (IsPullback.of_hasPullback (ι ≫ ρ') h).flip
    · rw [hm1]
    · exact (IsPullback.of_hasPullback ρ' h).flip
  haveI : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb ‹_›
  have hinv : θ.inv ≫ pullback.snd ρ g = pullback.snd ρ' h := by
    rw [Iso.inv_comp_eq, hθ]
  refine ⟨m ≫ θ.inv, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hinv, hm2]
  · intro y hy
    obtain ⟨a, ha⟩ := hy
    obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := ι) (g := pullback.fst ρ' h) a (θ.hom.base y) ha
    let ei := hpb.isoPullback
    have h1 : ei.inv ≫ m = pullback.snd ι (pullback.fst ρ' h) := by
      rw [Iso.inv_comp_eq, ← hpb.isoPullback_hom_snd]
    refine ⟨ei.inv.base z, ?_⟩
    have h3 : m.base (ei.inv.base z) = θ.hom.base y :=
      (congrArg (fun f => f.base z) h1).trans hz2
    show θ.inv.base (m.base (ei.inv.base z)) = _
    rw [h3]
    have : θ.hom ≫ θ.inv = 𝟙 _ := θ.hom_inv_id
    exact congrArg (fun f => f.base y) this

/-- The comparison `X ×_Y W ⟶ X ×_B V` induced by a morphism `p : W ⟶ Y ×_B V`. -/
private noncomputable def toFibreProduct {X Y B V W : Scheme.{u}} (ρ : X ⟶ Y) (f : Y ⟶ B)
    (q : V ⟶ B) (p : W ⟶ pullback f q) :
    pullback ρ (p ≫ pullback.fst f q) ⟶ pullback (ρ ≫ f) q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ p ≫ pullback.snd f q) (by
    have h1 := pullback.condition (f := ρ) (g := p ≫ pullback.fst f q)
    have h2 := pullback.condition (f := f) (g := q)
    calc pullback.fst ρ (p ≫ pullback.fst f q) ≫ ρ ≫ f
        = (pullback.fst ρ (p ≫ pullback.fst f q) ≫ ρ) ≫ f := by rw [Category.assoc]
      _ = (pullback.snd ρ (p ≫ pullback.fst f q) ≫ p ≫ pullback.fst f q) ≫ f := by rw [h1]
      _ = pullback.snd ρ (p ≫ pullback.fst f q) ≫ p ≫ pullback.fst f q ≫ f := by
          simp only [Category.assoc]
      _ = _ := by rw [h2]; simp only [Category.assoc])

@[reassoc]
private lemma toFibreProduct_fst {X Y B V W : Scheme.{u}} (ρ : X ⟶ Y) (f : Y ⟶ B)
    (q : V ⟶ B) (p : W ⟶ pullback f q) :
    toFibreProduct ρ f q p ≫ pullback.fst (ρ ≫ f) q = pullback.fst ρ (p ≫ pullback.fst f q) :=
  pullback.lift_fst _ _ _

@[reassoc]
private lemma toFibreProduct_snd {X Y B V W : Scheme.{u}} (ρ : X ⟶ Y) (f : Y ⟶ B)
    (q : V ⟶ B) (p : W ⟶ pullback f q) :
    toFibreProduct ρ f q p ≫ pullback.snd (ρ ≫ f) q =
      pullback.snd ρ (p ≫ pullback.fst f q) ≫ p ≫ pullback.snd f q :=
  pullback.lift_snd _ _ _

private lemma etale_toFibreProduct {X Y B V W : Scheme.{u}} (ρ : X ⟶ Y) (f : Y ⟶ B)
    (q : V ⟶ B) [Etale q] (p : W ⟶ pullback f q) [Etale p] :
    Etale (toFibreProduct ρ f q p) := by
  haveI : Etale (pullback.fst (ρ ≫ f) q) := inferInstance
  haveI : Etale (toFibreProduct ρ f q p ≫ pullback.fst (ρ ≫ f) q) := by
    rw [toFibreProduct_fst]
    haveI : Etale (p ≫ pullback.fst f q) := inferInstance
    infer_instance
  exact Etale.of_comp _ (pullback.fst (ρ ≫ f) q)

/-- Membership of `ρ (fstP (ι₁ y))` in `D` is equivalent to membership of `fstZ (ω y)` in `Bτ`,
given pointwise commutation of the maps and the correspondences `hD` and `hB` of the sets. -/
private lemma mem_iff_aux {W₁ Z P W X Y S' Xτ : Type*} (ω : W₁ → Z) (u : Z → P) (ι₁ : W₁ → P)
    (hω : ∀ y, u (ω y) = ι₁ y) (fstP : P → X) (sndP : P → W) (ρ : X → Y) (g : W → Y)
    (hP : ∀ a, ρ (fstP a) = g (sndP a)) (sndZ : Z → W) (hu : ∀ z, sndP (u z) = sndZ z)
    (fstZ : Z → Xτ) (j : Xτ → S') (h : W → S') (hZ : ∀ z, j (fstZ z) = h (sndZ z))
    (D : Set Y) (Bσ : Set S') (hD : ∀ w, g w ∈ D ↔ h w ∈ Bσ) (Bτ : Set Xτ)
    (hB : ∀ t, j t ∈ Bσ ↔ t ∈ Bτ) (y : W₁) :
    ρ (fstP (ι₁ y)) ∈ D ↔ fstZ (ω y) ∈ Bτ := by
  rw [← hω y, hP, hu, hD, ← hZ, hB]

/-- The composites `c₁ ≫ sQ` and `p₁ ≫ sT` to `V` agree, given the stated factorisations. -/
private lemma c_snd_eq {C : Type*} [Category C] {W₁ Z P W E F V Q T'' : C}
    (ω : W₁ ⟶ Z) (u : Z ⟶ P) (ι₁ : W₁ ⟶ P) (hω : ω ≫ u = ι₁) (sP : P ⟶ W) (sZ : Z ⟶ W)
    (huz : u ≫ sP = sZ) (c : W ⟶ E) (sE : E ⟶ V) (p : W ⟶ F) (sF : F ⟶ V)
    (hc : c ≫ sE = p ≫ sF) (c₁ : W₁ ⟶ Q) (sQ : Q ⟶ V) (hc₁ : c₁ ≫ sQ = ω ≫ sZ ≫ c ≫ sE)
    (p₁ : W₁ ⟶ T'') (sT : T'' ⟶ V) (hp₁ : p₁ ≫ sT = ι₁ ≫ sP ≫ p ≫ sF) :
    c₁ ≫ sQ = p₁ ≫ sT := by
  subst hω huz
  rw [hc₁, hp₁, hc]
  simp only [Category.assoc]

private lemma hom_apply_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (a : X) : f a = g a := by
  rw [h]

private lemma mem_congr_aux {α : Type*} (S : Set α) {a b : α} (h : a = b) : a ∈ S ↔ b ∈ S := by
  rw [h]

private lemma comp_eq_of_comp_eq {T S O A : Scheme.{u}} {j tmid : T ⟶ S} (h1 : j = tmid)
    {tmσ : S ⟶ O} {tmτ : T ⟶ O} (h2 : tmid ≫ tmσ = tmτ) (hov : O ⟶ A) :
    tmτ ≫ hov = j ≫ tmσ ≫ hov := by
  subst h1 h2
  simp

private lemma etale_comp_liftPullback {T S A V W W' : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν)
    (ω : W' ⟶ pullback j (c ≫ pullback.fst π ν)) [Etale ω] [Etale c] :
    Etale (ω ≫ liftPullback j π ν gT hg c) := by
  haveI := etale_liftPullback j π ν gT hg c
  infer_instance

/-- A morphism from `W'` into `T ×_A V` through the base change of `c` along `j : T ⟶ S`,
described by its properties. -/
private lemma exists_comp_liftPullback {T S A V W W' : Scheme.{u}} (j : T ⟶ S) (π : S ⟶ A)
    (ν : V ⟶ A) (gT : T ⟶ A) (hg : gT = j ≫ π) (c : W ⟶ pullback π ν)
    (ω : W' ⟶ pullback j (c ≫ pullback.fst π ν)) [Etale ω] [Etale c] :
    ∃ c₁ : W' ⟶ pullback gT ν, Etale c₁ ∧
      c₁ ≫ pullback.fst gT ν = ω ≫ pullback.fst j (c ≫ pullback.fst π ν) ∧
      c₁ ≫ pullback.snd gT ν = ω ≫ pullback.snd j (c ≫ pullback.fst π ν) ≫ c ≫ pullback.snd π ν :=
  ⟨ω ≫ liftPullback j π ν gT hg c, etale_comp_liftPullback j π ν gT hg c ω,
    by rw [Category.assoc, liftPullback_fst], by rw [Category.assoc, liftPullback_snd]⟩

/-- An étale morphism from `W'` into `X ×_B V` through `X ×_Y W`, described by its properties. -/
private lemma exists_comp_toFibreProduct {X Y B V W W' : Scheme.{u}} (ρ : X ⟶ Y) (f : Y ⟶ B)
    (q : V ⟶ B) [Etale q] (p : W ⟶ pullback f q) [Etale p]
    (ι₁ : W' ⟶ pullback ρ (p ≫ pullback.fst f q)) [Etale ι₁] :
    ∃ p₁ : W' ⟶ pullback (ρ ≫ f) q, Etale p₁ ∧
      p₁ ≫ pullback.fst (ρ ≫ f) q = ι₁ ≫ pullback.fst ρ (p ≫ pullback.fst f q) ∧
      p₁ ≫ pullback.snd (ρ ≫ f) q = ι₁ ≫ pullback.snd ρ (p ≫ pullback.fst f q) ≫ p ≫
        pullback.snd f q ∧
      p₁ ≫ pullback.snd (ρ ≫ f) q ≫ q =
        ι₁ ≫ pullback.fst ρ (p ≫ pullback.fst f q) ≫ ρ ≫ f := by
  haveI := etale_toFibreProduct ρ f q p
  refine ⟨ι₁ ≫ toFibreProduct ρ f q p, inferInstance,
    by rw [Category.assoc, toFibreProduct_fst], by rw [Category.assoc, toFibreProduct_snd], ?_⟩
  rw [Category.assoc, ← pullback.condition (f := ρ ≫ f) (g := q), toFibreProduct_fst_assoc]

/-- The toric morphism of `φ` on a subcone is the toric morphism `X_{id_N}` of the inclusion
followed by the toric morphism of `φ`. -/
private theorem toricMorphism_id_comp {k : Type*} [CommRing k] {N : Type} [AddCommGroup N] {n : ℕ}
    {τ σ : Set (ℝ ⊗[ℤ] N)} {O : Set (ℝ ⊗[ℤ] (Fin n → ℤ))} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hτσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (hσ : Set.MapsTo (φ.baseChange ℝ) σ O) (hτ : Set.MapsTo (φ.baseChange ℝ) τ O) :
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      LinearMap.id LinearMap.id (fun _ _ => rfl) hτσ ≫
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) hσ =
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) hτ := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

/-- A point of an open subscheme `u(Z)` of a normal locally noetherian scheme has an affine open
neighbourhood contained in `u(Z)` which is an integral scheme (lying in a connected component). -/
private lemma exists_affineOpen_integral {P Z : Scheme.{u}} [IsLocallyNoetherian P] [IsNormal P]
    (u : Z ⟶ P) [IsOpenImmersion u] {x : P} (hx : x ∈ Set.range u.base) :
    ∃ W : P.Opens, IsAffineOpen W ∧ x ∈ W ∧ (W : Set P) ⊆ Set.range u.base ∧
      IsIntegral W.toScheme := by
  obtain ⟨⟨U, hU, hUint, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := P)
  have hxU : x ∈ U (ConnectedComponents.mk x) := by
    rw [← SetLike.mem_coe, hU]; rfl
  have hxV : x ∈ u.opensRange ⊓ U (ConnectedComponents.mk x) := ⟨hx, hxU⟩
  obtain ⟨W, hW, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset hxV
  refine ⟨W, hW, hxW, fun y hy => (hWsub hy).1, ?_⟩
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  haveI := (hUint (ConnectedComponents.mk x)).1
  exact isIntegral_of_isOpenImmersion (P.homOfLE (fun y hy => (hWsub hy).2 : W ≤ U _))

/-- An integral affine open of a scheme locally of finite type over a variety is a variety. -/
private lemma isVariety_open {k : Type u} [Field k] {X P : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (a : P ⟶ X) [LocallyOfFiniteType a] (hs : AlgebraicGeometry.IsVariety k s) (W : P.Opens)
    (hW : IsAffineOpen W) [IsIntegral W.toScheme] :
    AlgebraicGeometry.IsVariety k (W.ι ≫ a ≫ s) := by
  haveI := hs
  haveI : IsAffine W.toScheme := hW
  haveI : LocallyOfFiniteType (W.ι ≫ a ≫ s) := inferInstance
  generalize W.ι ≫ a ≫ s = m at *
  haveI : IsSeparated m := inferInstance
  haveI : QuasiCompact m := inferInstance
  exact AlgebraicGeometry.IsVariety.mk

/-- If `ρ : X ⟶ Y` is chartwise toric over `(f, D_Y, D_B)` and `X` is a normal variety, then every
closed point `x` of `X` has a toroidal chart of `ρ ≫ f` with respect to `(ρ⁻¹(Supp D_Y)_red, D_B)`
whose cone is smooth. -/
private theorem exists_toroidalChart_isSmooth_aux {k : Type u} [Field k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {DY : Divisor Y}
    {ρ : X ⟶ Y} (hρ : IsChartwiseToric sB DB f DY ρ)
    (hX : AlgebraicGeometry.IsVariety k (ρ ≫ f ≫ sB)) [IsNormal X]
    {x : X} (hx : x ∈ closedPoints X) :
    ∃ C : ToroidalChart sB DB (ρ ≫ f) (preimageDivisor ρ DY.supp) x,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ := by
  classical
  haveI := hX
  haveI : LocallyOfFiniteType (ρ ≫ f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ f ≫ sB)
  haveI : QuasiCompact (ρ ≫ f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (ρ ≫ f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hsupp : ((preimageDivisor ρ DY.supp).supp : Set X) = ρ.base ⁻¹' (DY.supp : Set Y) := by
    refine supp_preimageDivisor_eq ρ DY.supp ?_
    intro T hT
    obtain ⟨E, hE⟩ := hρ.exists_primeDivisor_support_eq hT
    set e := irreducibleSetEquivPoints (α := X) with he
    have hTE : T = e.symm E.genericPoint := by
      apply TopologicalSpace.IrreducibleCloseds.ext
      rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      rfl
    rw [hTE, Order.coheight_orderIso]
    exact E.coheight_genericPoint
  obtain ⟨Ch, hCh⟩ := hρ x hx
  letI := Ch.addCommGroup
  haveI := Ch.free
  haveI := Ch.finite
  obtain ⟨X', ρ', θ, hθ, τ, hτσ, hτsm, ι, hι, hιρ, x', -, hx'1, hx'2, hx'3⟩ := hCh
  haveI := hι
  haveI : Etale Ch.q := Ch.isSNCChart.etale
  haveI := Ch.etale_p
  haveI := Ch.etale_c
  have hτrp := isRationalPolyhedral_of_isSmooth hτsm
  have hτs : (τ : ConvexCone ℝ (ℝ ⊗[ℤ] Ch.N)).Salient :=
    fun v hv hv0 hnv => Ch.salient v (hτσ hv) hv0 (hτσ hnv)
  have hB := PointedCone.IsRationalPolyhedral.preimage_toricMorphism_id_support_toricBoundary
    (k := k) (𝕜 := ℝ) (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N)
    Ch.isRationalPolyhedral Ch.salient hτrp hτσ
  obtain ⟨u, hu, hu_snd, hu_range⟩ := exists_isOpenImmersion_pullback_iso ρ
    (Ch.p ≫ pullback.fst f Ch.q) ρ' (Ch.c ≫ pullback.fst _ _) θ hθ ι
  haveI := hu
  haveI : Etale (Ch.p ≫ pullback.fst f Ch.q) := inferInstance
  haveI : Etale (pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q)) := inferInstance
  haveI : IsNormal (pullback ρ (Ch.p ≫ pullback.fst f Ch.q)) :=
    isNormal_of_etale (pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q))
  haveI : IsLocallyNoetherian (pullback ρ (Ch.p ≫ pullback.fst f Ch.q)) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q) ≫ ρ ≫ f ≫ sB)
  obtain ⟨W₁, hW₁aff, hx'W, hW₁sub, hW₁int⟩ := exists_affineOpen_integral u (hu_range x' hx'3)
  haveI := hW₁int
  have hrange : Set.range W₁.ι ⊆ Set.range u := (Scheme.Opens.range_ι W₁).trans_le hW₁sub
  obtain ⟨ω, hω⟩ : ∃ ω : W₁.toScheme ⟶ pullback (ι ≫ ρ') (Ch.c ≫ pullback.fst _ _),
      ω ≫ u = W₁.ι :=
    ⟨IsOpenImmersion.lift u W₁.ι hrange, IsOpenImmersion.lift_fac _ _ _⟩
  haveI : IsOpenImmersion ω := by
    haveI : IsOpenImmersion (ω ≫ u) := by rw [hω]; infer_instance
    exact IsOpenImmersion.of_comp ω u
  obtain ⟨p₁, hp₁et, hp₁fst, hp₁snd, hp₁sq⟩ := exists_comp_toFibreProduct ρ f Ch.q Ch.p W₁.ι
  obtain ⟨c₁, hc₁et, hc₁fst, hc₁snd⟩ := exists_comp_liftPullback (ι ≫ ρ') _ _ _
    (comp_eq_of_comp_eq hιρ (toricMorphism_id_comp (k := k) Ch.φ
      (fun v hv => by rw [LinearMap.baseChange_id]; exact hτσ hv) Ch.mapsTo
      (fun v hv => Ch.mapsTo (hτσ hv))) _) Ch.c ω
  refine ⟨{
    V := Ch.V
    q := Ch.q
    b' := Ch.b'
    n := Ch.n
    z := Ch.z
    i := Ch.i
    isSNCChart := Ch.isSNCChart
    N := Ch.N
    addCommGroup := Ch.addCommGroup
    free := Ch.free
    finite := Ch.finite
    σ := τ
    isRationalPolyhedral := hτrp
    salient := hτs
    φ := Ch.φ
    mapsTo := fun v hv => Ch.mapsTo (hτσ hv)
    surjective := Ch.surjective
    W := W₁.toScheme
    p := p₁
    etale_p := hp₁et
    w := ⟨x', hx'W⟩
    fst_apply := ?_
    snd_apply := ?_
    isVariety := ?_
    c := c₁
    etale_c := hc₁et
    c_snd := ?_
    preimage_supp := ?_ }, hτsm⟩
  · exact (congrArg (fun m => m ⟨x', hx'W⟩) hp₁fst).trans hx'1
  · have h2 := Ch.snd_apply
    rw [← hx'2] at h2
    exact (congrArg (fun m => m ⟨x', hx'W⟩) hp₁snd).trans h2
  · have hrel : p₁ ≫ pullback.snd (ρ ≫ f) Ch.q ≫ Ch.q ≫ sB =
        W₁.ι ≫ pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q) ≫ ρ ≫ f ≫ sB := by
      calc _ = (p₁ ≫ pullback.snd (ρ ≫ f) Ch.q ≫ Ch.q) ≫ sB := by simp only [Category.assoc]
        _ = (W₁.ι ≫ pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q) ≫ ρ ≫ f) ≫ sB := by
            rw [hp₁sq]
        _ = _ := by simp only [Category.assoc]
    rw [hrel]
    exact isVariety_open (ρ ≫ f ≫ sB) (pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q)) hX W₁
      hW₁aff
  · exact c_snd_eq ω u W₁.ι hω _ _ hu_snd Ch.c _ Ch.p _ Ch.c_snd c₁ _ hc₁snd p₁ _ hp₁snd
  · have hB' : ⇑(ι ≫ ρ') ⁻¹' ((toricBoundary k ℝ
        (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N) Ch.σ).support :
          Set (affineToricVariety k ℝ
            (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N) (Ch.σ : Set (ℝ ⊗[ℤ] Ch.N)))) =
        ((toricBoundary k ℝ
        (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N) τ).support : Set _) := by
      rw [hιρ]; exact hB
    refine Set.ext fun y => ?_
    have a1 := congrArg (fun m => m y) hp₁fst
    have a2 := congrArg (fun m => m y) hc₁fst
    refine (mem_congr_aux _ a1).trans ((Set.ext_iff.mp hsupp _).trans ?_)
    refine Iff.trans ?_ (mem_congr_aux _ a2).symm
    exact mem_iff_aux (⇑ω) (⇑u) (⇑W₁.ι) (hom_apply_eq hω)
      (⇑(pullback.fst ρ (Ch.p ≫ pullback.fst f Ch.q)))
      (⇑(pullback.snd ρ (Ch.p ≫ pullback.fst f Ch.q))) (⇑ρ) (⇑(Ch.p ≫ pullback.fst f Ch.q))
      (hom_apply_eq pullback.condition)
      (⇑(pullback.snd (ι ≫ ρ') (Ch.c ≫ pullback.fst _ _)))
      (hom_apply_eq hu_snd)
      (⇑(pullback.fst (ι ≫ ρ') (Ch.c ≫ pullback.fst _ _))) (⇑(ι ≫ ρ'))
      (⇑(Ch.c ≫ pullback.fst _ _))
      (hom_apply_eq pullback.condition) _ _
      (fun w => Set.ext_iff.mp Ch.preimage_supp w) _
      (fun t => Set.ext_iff.mp hB' t) y

end Aux

/-- **Chartwise toric morphisms give smooth toroidal charts.** If `ρ : X ⟶ Y` is chartwise toric
over `(f, D_Y, D_B)` and `X` is a normal variety (through `ρ ≫ f ≫ s_B`), then every closed point
`x` of `X` has a toroidal chart of `ρ ≫ f` with respect to `(ρ⁻¹(Supp D_Y)_red, D_B)` whose cone
is smooth. -/
@[mmp "lem_tsr_res2_chartwise_toroidal"]
public theorem IsChartwiseToric.exists_toroidalChart_isSmooth {k : Type u} [Field k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {DY : Divisor Y}
    {ρ : X ⟶ Y} (hρ : IsChartwiseToric sB DB f DY ρ)
    (hX : AlgebraicGeometry.IsVariety k (ρ ≫ f ≫ sB)) [IsNormal X]
    {x : X} (hx : x ∈ closedPoints X) :
    ∃ C : ToroidalChart sB DB (ρ ≫ f) (preimageDivisor ρ DY.supp) x,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ :=
  exists_toroidalChart_isSmooth_aux hρ hX hx

end MMP
