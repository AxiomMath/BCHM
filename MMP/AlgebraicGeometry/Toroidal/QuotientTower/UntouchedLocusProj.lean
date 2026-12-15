module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStep
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.Birational
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepLocalMaps

/-!
# The relative `Proj` of the invariants of a good quotient over the untouched locus

Let `(W_i, T_i) → ⋯ → (W_0, 1)` be a cobordant sequence with composite `σ_{i,0} : W_i → W_0` of
its blow-ups, let `(K, d)` be a centre on `W_i`, and let `π_i : W_i → Y_i` be a good quotient. Let
`𝒜` be the graded algebra of invariants, identified over every affine open `V ⊆ Y_i`, with
`π_i⁻¹(V) = Spec R`, with `⨁_{e ≥ 0} J_e(R)_0 u^e`, and let `τ : Proj_{Y_i} 𝒜 → Y_i` be its
relative `Proj`. Let `ρ_i : Y_i → W_0` satisfy `ρ_i ∘ π_i = σ_{i,0}`. Then `τ` is an isomorphism
over `ρ_i⁻¹(V)` for every open `V ⊆ W_0` disjoint from `σ_{i,0}(V(K))`: there `π_i⁻¹ ρ_i⁻¹(V)`
misses `V(K)`, so every `J_e` is the unit ideal, `𝒜 = 𝒪[u]` with `u` of degree `1`, and
`Proj 𝒪[u] = D_+(u) = Spec 𝒪`.

In particular `τ` is an isomorphism over `ρ_i⁻¹(U^{(i+1)})`, where
`U^{(i+1)} = U^{(i)} ∖ σ_{i,0}(V(K))` is the untouched locus of the sequence extended by the
blow-up along `K^{1/d}`, and `U^{(i)}` is the untouched locus of the original sequence.

## Main results

* `IsGoodQuotient.isIso_relativeProjToBase_restrict_preimage`: the relative `Proj` of the graded
  algebra of invariants is an isomorphism over the preimage under `ρ_i` of every open of `W_0`
  disjoint from `σ_{i,0}(V(K))`.

## Implementation notes

* Włodarczyk states the lemma over `ρ_i⁻¹(U^{(i+1)})`, where `U^{(i)} ⊇ U^{(i+1)}` are the
  untouched loci (`CobordantSequence.untouchedLocus`) of the sequence ending at `W_i` and of its
  extension by the blow-up along `K^{1/d}`, and assumes moreover that `ρ_i` is an isomorphism over
  `U^{(i)}`. By the recursive definition of the untouched locus,
  `U^{(i+1)} = U^{(i)} ∖ σ_{i,0}(V(K))`, so every open `V ⊆ U^{(i+1)}` is disjoint from
  `σ_{i,0}(V(K))`; the conclusion holds for all such opens, and neither the inclusion `V ⊆ U^{(i)}`
  nor the hypothesis on `ρ_i` over `U^{(i)}` is needed: the identification
  `𝒪_{Y_i}(V') ≅ 𝒪(π_i⁻¹ V')_0` comes from the good quotient itself.
* "`τ` restricts to an isomorphism over the open `ρ_i⁻¹(V)`" is `IsIso (τ ∣_ ρ_i⁻¹(V))`, the
  convention of `CobordantSequence.exists_isGoodQuotient_isGrothendieckProjective`.
* As in `IsGoodQuotient.exists_isGoodQuotient_relativeProj`, `𝒜` is given with its identification
  `ι` of `𝒜_e(V)` with `J_e(R)_0 ⊆ R` over the affine opens `V ⊆ Y_i`; the relative `Proj` is
  `Stacks.RelativeProj.Situation.relativeProj` with
  `τ = Stacks.RelativeProj.Situation.relativeProjToBase`. The data of the blow-up of `W_i` itself,
  the toroidality and stability of the centre, and the finiteness hypotheses play no role in this
  statement, and are omitted; `Spec k[M]` may act on `W_i` by any action for which `π_i` is a good
  quotient.
* The exponent `d` of the centre `K^{1/d}` is assumed positive, as it is for a toroidal centre
  (`IsToroidalCentre.pos`). For `d = 0` the ideals `J_e`, `e ≥ 1`, vanish on every affine open
  where `K` is not the unit ideal, including opens off `V(K)`, and the statement fails.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090, Thm. principalization (1)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section Aux

open Stacks.RelativeProj HomogeneousLocalization

variable {X : Scheme.{u}} {𝒮 : Situation.{u}} {π : X ⟶ 𝒮.base}
  {ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V)}

/-- If the identification `ι` is multiplicative, the invariants of degree `e` over an affine open
lie in `𝒪_Y(V)`, and `1` is a section of degree one, then the section ring over `V` is
`𝒪_Y(V)[u]` and `Proj` of it is `V`. -/
private theorem isIso_projInclusionToOpen_of_one_mem
    {V : 𝒮.base.Opens} (hV : IsAffineOpen V)
    (hinj : ∀ e : ℤ, Function.Injective (ι V e))
    (hadd : ∀ (e : ℤ) (x y : (𝒮.algebra.piece e).val.obj (op V)),
      ι V e (x + y) = ι V e x + ι V e y)
    (hsmul : ∀ (e : ℤ) (r : 𝒮.base.ringCatSheaf.obj.obj (op V))
      (x : (𝒮.algebra.piece e).val.obj (op V)), ι V e (r • x) = π.app V r * ι V e x)
    (hmul : ∀ (i j : ℤ) (x : (𝒮.algebra.piece i).val.obj (op V))
      (y : (𝒮.algebra.piece j).val.obj (op V)),
      ι V (i + j) ((𝒮.algebra.mul i j).app (op V) x y) = ι V i x * ι V j y)
    (hone : ι V 0 (𝒮.algebra.one.eval (op V)) = 1)
    (hπ : Function.Injective (π.app V))
    (hR : ∀ (e : ℕ) (x : (𝒮.algebra.piece (e : ℤ)).val.obj (op V)),
      ι V e x ∈ Set.range (π.app V))
    (hu : ∃ u : (𝒮.algebra.piece ((1 : ℕ) : ℤ)).val.obj (op V), ι V ((1 : ℕ) : ℤ) u = 1) :
    IsIso (𝒮.projInclusionToOpen V hV) := by
  have hbij : Function.Bijective (fun r : 𝒮.base.ringCatSheaf.obj.obj (op V) =>
      r • PresheafOfModules.sections.eval 𝒮.algebra.one (op V)) := by
    constructor
    · intro r r' h
      apply hπ
      have := congrArg (ι V 0) h
      simp only [hsmul, hone, mul_one] at this
      exact this
    · intro x
      obtain ⟨r, hr⟩ := hR 0 x
      refine ⟨r, hinj 0 ?_⟩
      have h := hsmul 0 r (PresheafOfModules.sections.eval 𝒮.algebra.one (op V))
      rw [hone, mul_one] at h
      exact h.trans hr
  haveI := 𝒮.isIso_sectionRingZeroMap V hbij
  have h0 : ∀ e : ℤ, ι V e 0 = 0 := fun e =>
    add_left_cancel (a := ι V e 0) (by rw [← hadd e 0 0, add_zero, add_zero])
  obtain ⟨u, hu1⟩ := hu
  have hs : DirectSum.of (𝒮.sectionPieces V) 1 u ∈ 𝒮.sectionRingGrading V 1 :=
    AddMonoidHom.mem_range.2 ⟨u, rfl⟩
  have hIs : Iota 𝒮 π ι V 1 (DirectSum.of (𝒮.sectionPieces V) 1 u) = 1 := by
    rw [Iota_of]; exact hu1
  haveI : IsIso (Proj.toSpecZero (𝒮.sectionRingGrading V)) := by
    refine MMP.ProjectiveSpectrum.isIso_toSpecZero_of_forall_eq_mul_pow _
      (DirectSum.of (𝒮.sectionPieces V) 1 u) hs ?_ ?_
    · intro n a ha
      obtain ⟨a0, rfl⟩ := ha
      obtain ⟨r, hr⟩ := hR n a0
      have hc0 := 𝒮.sectionRingBaseMap_mem_zero V r
      have hcs : 𝒮.sectionRingBaseMap V r * DirectSum.of (𝒮.sectionPieces V) 1 u ^ n ∈
          𝒮.sectionRingGrading V n := by
        have := SetLike.mul_mem_graded hc0 (SetLike.pow_mem_graded n hs)
        simpa using this
      obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 hcs
      refine ⟨𝒮.sectionRingBaseMap V r, hc0, ?_⟩
      have h1 := Iota_mul (π := π) (ι := ι) V hmul hc0 (SetLike.pow_mem_graded n hs)
      have h2 : Iota 𝒮 π ι V (n • 1) (DirectSum.of (𝒮.sectionPieces V) 1 u ^ n) = 1 := by
        rw [Iota_pow (π := π) (ι := ι) V hmul hone hs n, hIs, one_pow]
      rw [Iota_base (π := π) (ι := ι) V hsmul hone r, h2, mul_one,
        show (0 + n • 1 : ℕ) = n by simp, ← hb, Iota_of] at h1
      have : a0 = b := hinj n (hr.symm.trans h1.symm)
      rw [← hb, this]
    · intro c hc n hcn
      obtain ⟨c0, rfl⟩ := AddMonoidHom.mem_range.1 hc
      have h1 := Iota_mul (π := π) (ι := ι) V hmul (SetLike.pow_mem_graded n hs) hc
      have h2 := Iota_pow (π := π) (ι := ι) V hmul hone hs n
      rw [hcn] at h1
      rw [hIs, one_pow] at h2
      have h3 : Iota 𝒮 π ι V (n • 1 + 0) (0 : 𝒮.sectionRing V) = 0 := by
        have : (0 : 𝒮.sectionRing V) = DirectSum.of (𝒮.sectionPieces V) (n • 1 + 0) 0 := by simp
        rw [this, Iota_of]
        exact h0 _
      rw [h3, h2, one_mul, Iota_of] at h1
      have : c0 = 0 := hinj 0 (h1.symm.trans (h0 0).symm)
      rw [this, map_zero]
  rw [Situation.projInclusionToOpen]
  infer_instance

/-- If the relative `Proj` over an affine open `V` is `V`, the structure morphism restricts to an
isomorphism over `V`. -/
private theorem isIso_restrict_of_isIso_projInclusion (𝒮 : Situation.{u})
    {V : 𝒮.base.Opens} (hV : IsAffineOpen V) [IsIso (𝒮.projInclusionToOpen V hV)] :
    IsIso (𝒮.relativeProjToBase ∣_ V) := by
  have hpb := (𝒮.relativeProjChart_isPullback ⟨V, hV⟩).flip
  have hpb' := (isPullback_morphismRestrict 𝒮.relativeProjToBase V)
  have e : (𝒮.relativeProjToBase ∣_ V) = hpb'.isoPullback.hom ≫ hpb.isoPullback.inv ≫
      𝒮.projInclusionToOpen V hV := by
    rw [hpb.isoPullback_inv_fst, hpb'.isoPullback_hom_fst]
  rw [e]
  infer_instance

end Aux

/-- A morphism of schemes is an isomorphism over an open `W` of the target as soon as it is one
over every affine open contained in `W`. -/
private theorem isIso_morphismRestrict_of_forall_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    (W : Y.Opens) (h : ∀ V : Y.Opens, IsAffineOpen V → V ≤ W → IsIso (f ∣_ V)) :
    IsIso (f ∣_ W) := by
  have : MorphismProperty.isomorphisms Scheme (f ∣_ W) := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) fun x => ?_
    obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := x.1) (U := W) x.2
    refine ⟨W.ι ⁻¹ᵁ V, hxV, ?_⟩
    have hVeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 hVW
    have h1 : IsIso (f ∣_ (W.ι ''ᵁ (W.ι ⁻¹ᵁ V))) := by rw [hVeq]; exact h V hV hVW
    have e := morphismRestrict_morphismRestrict_ι_isoImage_hom f W (W.ι ⁻¹ᵁ V)
    have h3 : IsIso (X.homOfLE (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ V)).le) :=
      (X.isoOfEq (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ V))).isIso_hom
    have h2 : IsIso (f ∣_ W ∣_ (W.ι ⁻¹ᵁ V) ≫ (W.ι.isoImage (W.ι ⁻¹ᵁ V)).hom) := by
      rw [e]
      infer_instance
    show IsIso _
    exact IsIso.of_isIso_comp_right _ (W.ι.isoImage (W.ι ⁻¹ᵁ V)).hom
  exact this

/-- Over an affine open disjoint from the support of an ideal sheaf, the ideal sheaf is trivial. -/
private theorem ideal_eq_top_of_forall_notMem_support {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) (hU : ∀ x ∈ (U : Z.Opens), x ∉ K.support) : K.ideal U = ⊤ := by
  have h1 := Scheme.IdealSheafData.coe_support_inter K U
  have h2 : (K.support : Set Z) ∩ (U : Set Z) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    exact hU x hx2 hx1
  have h3 : Z.zeroLocus (U := U.1) (K.ideal U : Set Γ(Z, U.1)) ∩ (U : Set Z) = ∅ := by
    rw [← h1, h2]
  have h4 := U.2.fromSpec_image_zeroLocus (K.ideal U : Set Γ(Z, U.1))
  rw [h3] at h4
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 (Set.image_eq_empty.1 h4)

/-- Where `K` is trivial, so are all the ideals of sections `J_e(K, d)`, `d > 0`. -/
private theorem weightedSectionIdeal_ideal_eq_top_of_ideal_eq_top {Z : Scheme.{u}}
    (K : Z.IdealSheafData) {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤)
    (e : ℤ) : (weightedSectionIdeal K d e).ideal Y = ⊤ := by
  obtain ⟨hid, -⟩ := coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Γ(Z, Y)) ∈ ((weightedSectionIdeal K d e).ideal Y : Set Γ(Z, Y)) := by
    rw [hid e Y]
    refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp, fun i => ?_⟩
    have : (K ^ e.toNat).ideal Y = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show K.ideal Y ^ e.toNat = ⊤
      rw [hY, Ideal.top_pow]
    rw [this, Ideal.top_pow]; trivial
  exact h1

/-- **The relative `Proj` over the untouched locus.** Let `S` be a cobordant sequence on `W`
ending at `W_i = X`, with composite `σ_{i,0} : X ⟶ W` of its blow-ups, let `K^{1/d}` be a centre on
`X`, and let `π : X ⟶ Y` be a good quotient by an action of `Spec k[M]`. Let `𝒜` be the graded
algebra of invariants, identified over every affine open `V ⊆ Y` with `⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e`
by `ι`, and `τ : Proj_Y 𝒜 ⟶ Y` its relative `Proj`. If `ρ : Y ⟶ W` satisfies `π ≫ ρ = σ_{i,0}`,
then `τ` is an isomorphism over `ρ⁻¹(V)` for every open `V ⊆ W` disjoint from `σ_{i,0}(V(K))`,
in particular over `ρ⁻¹(U^{(i+1)})`. -/
@[mmp "lem_tzn1_qt_tower_untouched"]
public theorem IsGoodQuotient.isIso_relativeProjToBase_restrict_preimage {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
    (K : X.IdealSheafData) (d : ℕ) (hd : 0 < d)
    (M : Type u) [AddCommMonoid M]
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {Y : Scheme.{u}} {π : X ⟶ Y}
    (hπ : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M π)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (hι : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk (fX ≫ sB)) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x)))
    (ρ : Y ⟶ W) :
    let σ₀ : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    π ≫ ρ = σ₀ →
      ∀ V : W.Opens, Disjoint (V : Set W) (σ₀.base '' (K.support : Set X)) →
        IsIso (𝒮.relativeProjToBase ∣_ (ρ ⁻¹ᵁ V)) := by
  intro σ₀ 𝒮 hρ V hV
  haveI : IsAffineHom π := hπ.1
  refine isIso_morphismRestrict_of_forall_affine _ _ fun V' hV' hle => ?_
  have hO : IsAffineOpen (π ⁻¹ᵁ V') := hV'.preimage π
  obtain ⟨hinj, hrange, hadd, hsmul, hmul, hone, -⟩ := hι V' hV' hO
  obtain ⟨hπinj, hπrange⟩ := hπ.2.2 V' hV'
  have hmiss : ∀ x ∈ (π ⁻¹ᵁ V' : X.Opens), x ∉ K.support := by
    intro x hx hxK
    have h1 : π x ∈ V' := hx
    have h2 : ρ (π x) ∈ V := hle h1
    have h3 : σ₀.base x = ρ.base (π.base x) := by rw [← hρ]; rfl
    exact Set.disjoint_left.1 hV (show σ₀.base x ∈ V by rw [h3]; exact h2) ⟨x, hxK, rfl⟩
  have hK : K.ideal ⟨π ⁻¹ᵁ V', hO⟩ = ⊤ :=
    ideal_eq_top_of_forall_notMem_support K ⟨π ⁻¹ᵁ V', hO⟩ hmiss
  have hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V', hO⟩ = ⊤ := fun e =>
    weightedSectionIdeal_ideal_eq_top_of_ideal_eq_top K hd ⟨π ⁻¹ᵁ V', hO⟩ hK e
  have hR : ∀ (e : ℕ) (x : (𝒜.piece (e : ℤ)).val.obj (op V')),
      ι V' e x ∈ Set.range (π.app V') := by
    intro e x
    have h : ι V' e x ∈ Set.range (ι V' e) := ⟨x, rfl⟩
    rw [hrange e] at h
    rw [hπrange]
    exact h.2
  have hu : ∃ u : (𝒜.piece ((1 : ℕ) : ℤ)).val.obj (op V'), ι V' ((1 : ℕ) : ℤ) u = 1 := by
    have h : (1 : Γ(X, π ⁻¹ᵁ V')) ∈ Set.range (ι V' ((1 : ℕ) : ℤ)) := by
      rw [hrange 1]
      refine ⟨?_, ?_⟩
      · show (1 : Γ(X, π ⁻¹ᵁ V')) ∈
          ((weightedSectionIdeal K d ((1 : ℕ) : ℤ)).ideal ⟨π ⁻¹ᵁ V', hO⟩ : Set Γ(X, π ⁻¹ᵁ V'))
        rw [SetLike.mem_coe, hJ]; exact Submodule.mem_top
      · rw [← hπrange]; exact ⟨1, map_one _⟩
    exact h
  haveI := isIso_projInclusionToOpen_of_one_mem (𝒮 := 𝒮) (π := π) (ι := ι) hV' hinj hadd hsmul
    hmul hone hπinj hR hu
  exact isIso_restrict_of_isIso_projInclusion 𝒮 hV'

end MMP
