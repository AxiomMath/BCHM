module
public import MMP.AlgebraicGeometry.ProjectiveSpace.NoetherNormalization
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.VeroneseProjIsoNatural
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.Descent
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.SectionRingBaseChange

/-!
# The relative `Proj` of a Veronese subalgebra

Let `Y` be a scheme, `𝒜 = ⨁_{e ≥ 0} 𝒜_e` a quasi-coherent graded `𝒪_Y`-algebra and `d ≥ 1` an
integer. The Veronese subalgebra `𝒜^{(d)} = ⨁_{k ≥ 0} 𝒜_{dk}` is a quasi-coherent graded
`𝒪_Y`-algebra whose sections over an open `U` form the Veronese subring `𝒜(U)^{(d)}`. There is an
isomorphism `Proj_Y 𝒜 ≅ Proj_Y 𝒜^{(d)}` of schemes over `Y`, obtained by gluing isomorphisms
`Proj 𝒜(W) ≅ Proj 𝒜(W)^{(d)}` over the affine opens `W ⊆ Y`, natural in `W`.

## Main results

* `exists_iso_relativeProj_veronese`: `Proj_Y 𝒜 ≅ Proj_Y 𝒜^{(d)}` over `Y`.

## Implementation notes

A quasi-coherent graded `𝒪_Y`-algebra `𝒜` is given as `R.algebra` for
`R : Stacks.RelativeProj.Situation`: a scheme `Y = R.base` with a commutative `ℤ`-graded
`𝒪_Y`-algebra vanishing in negative degrees, with quasi-coherent pieces. The Veronese subalgebra
`𝒜^{(d)}` is a graded `𝒪_Y`-algebra `A` with `A.piece n = R.algebra.piece (n * d)` for every
`n : ℤ`, together with heterogeneous equalities identifying the multiplication and unit of `A` with
the multiplication and unit of `R.algebra`. Commutativity, vanishing in negative degrees and
quasi-coherence of `A` follow from the corresponding properties of `R.algebra`, so `A` is a
`Stacks.RelativeProj.Situation`. An isomorphism over `Y` is one commuting with the structure
morphisms `Stacks.RelativeProj.Situation.relativeProjToBase`.

For every open `W` of `Y`, the ring of sections of `A` over `W` is isomorphic, as a graded ring, to
the Veronese subring of the ring of sections of `R.algebra` over `W`.

## References

* [Stacks Project, Tag 0B5J](https://stacks.math.columbia.edu/tag/0B5J)
-/

open CategoryTheory AlgebraicGeometry Stacks.RelativeProj

universe u

namespace MMP.VeroneseIsoAux

open Stacks.Veronese

section Graded

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem irr_map_le (f : 𝒜 →+*ᵍ ℬ) :
    Ideal.map (f : A →+* B) (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (HomogeneousIdeal.irrelevant ℬ).toIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff] at hx
  rw [Ideal.mem_comap, HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff]
  have := GradedRingHom.map_directSumDecompose 𝒜 ℬ f (x := x) (i := 0)
  simp only [GradedRing.proj_apply] at hx ⊢
  have h0 : (DirectSum.decompose 𝒜 x 0 : A) = 0 := hx
  have h2 : (DirectSum.decompose ℬ (f x) 0 : B) = 0 := by
    rw [← this, h0]
    exact map_zero _
  exact h2

private theorem irr_le_map_of_comp (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (h : f.comp g = GradedRingHom.id ℬ) :
    HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜) := by
  intro x hx
  rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_map]
  have hgx : g x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    have := irr_map_le g (𝒜 := ℬ) (ℬ := 𝒜)
    exact this (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_iff.2 hx))
  have hx' : x = f (g x) := by
    have := congrArg (fun k : ℬ →+*ᵍ ℬ => k x) h
    simpa using this.symm
  rw [hx']
  exact Ideal.mem_map_of_mem _ hgx

private theorem exists_gradedInverse (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Bijective f)
    (hgr : ∀ (i : ℕ) (x : A), f x ∈ ℬ i → x ∈ 𝒜 i) :
    ∃ g : ℬ →+*ᵍ 𝒜, g.comp f = GradedRingHom.id 𝒜 ∧ f.comp g = GradedRingHom.id ℬ := by
  let e : A ≃+* B := RingEquiv.ofBijective (f : A →+* B) hf
  refine ⟨⟨(e.symm : B →+* A), fun {i x} hx => hgr i _ ?_⟩, ?_, ?_⟩
  · have h2 : (f : A →+* B) ((e.symm : B →+* A) x) = x := e.apply_symm_apply x
    show (f : A →+* B) ((e.symm : B →+* A) x) ∈ ℬ i
    rw [h2]
    exact hx
  · exact GradedRingHom.ext e.symm_apply_apply
  · exact GradedRingHom.ext e.apply_symm_apply

/-- The restriction of a graded ring homomorphism to Veronese subrings. -/
private noncomputable def veroneseMap (d : ℕ) (f : 𝒜 →+*ᵍ ℬ) :
    veroneseGrading 𝒜 d →+*ᵍ veroneseGrading ℬ d :=
  { toRingHom := ((f : A →+* B).comp (veroneseSubring 𝒜 d).subtype).codRestrict
      (veroneseSubring ℬ d) (fun x => by
        obtain ⟨x, hx⟩ := x
        simp only [RingHom.coe_comp, Function.comp_apply, Subring.subtype_apply]
        have hs : veroneseSubring 𝒜 d ≤ (veroneseSubring ℬ d).comap (f : A →+* B) := by
          refine Subring.closure_le.2 ?_
          intro y hy
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
          exact mem_veroneseSubring_of_mem ℬ (f.map_mem hn)
        exact hs hx)
    map_mem := fun {i x} hx => by
      rw [mem_veroneseGrading] at hx ⊢
      exact f.map_mem hx }

end Graded

section Iso

private noncomputable instance veroneseGR {S σ : Type u} [CommRing S] [SetLike σ S]
    [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ) [Fact (0 < d)] :
    GradedRing (veroneseGrading 𝒮 d) :=
  veroneseGradingGradedRing 𝒮 d Fact.out

variable {A B A' B' σ τ σ' τ' : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  [CommRing A'] [SetLike σ' A'] [AddSubgroupClass σ' A']
  [CommRing B'] [SetLike τ' B'] [AddSubgroupClass τ' B']
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒜' : ℕ → σ'} {ℬ' : ℕ → τ'}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒜'] [GradedRing ℬ']
  {d : ℕ} [Fact (0 < d)]

/-- The isomorphism `Proj 𝒜 ≅ Proj 𝒜'` induced by a graded isomorphism of `𝒜'` onto the
Veronese subring of `𝒜`. -/
private noncomputable def projIso (θ : 𝒜' →+*ᵍ veroneseGrading 𝒜 d) (hθ : Function.Bijective θ)
    (hgr : ∀ (i : ℕ) (x : A'), θ x ∈ veroneseGrading 𝒜 d i → x ∈ 𝒜' i) :
    AlgebraicGeometry.Proj 𝒜 ≅ AlgebraicGeometry.Proj 𝒜' :=
  veroneseProjIso 𝒜 d Fact.out ≪≫
    @asIso _ _ _ _
      (AlgebraicGeometry.Proj.map θ (irr_le_map_of_comp θ _
        (Classical.choose_spec (exists_gradedInverse θ hθ hgr)).2))
      (AlgebraicGeometry.Proj.isIso_map _
        (irr_le_map_of_comp _ θ (Classical.choose_spec (exists_gradedInverse θ hθ hgr)).1)
        (Classical.choose_spec (exists_gradedInverse θ hθ hgr)).1
        (Classical.choose_spec (exists_gradedInverse θ hθ hgr)).2)

private theorem projIso_hom (θ : 𝒜' →+*ᵍ veroneseGrading 𝒜 d) (hθ : Function.Bijective θ)
    (hgr : ∀ (i : ℕ) (x : A'), θ x ∈ veroneseGrading 𝒜 d i → x ∈ 𝒜' i)
    (h : HomogeneousIdeal.irrelevant (veroneseGrading 𝒜 d) ≤
      HomogeneousIdeal.map θ (HomogeneousIdeal.irrelevant 𝒜')) :
    (projIso θ hθ hgr).hom =
      (veroneseProjIso 𝒜 d Fact.out).hom ≫ AlgebraicGeometry.Proj.map θ h :=
  rfl

/-- Naturality of `projIso` in the restriction maps. -/
private theorem projIso_natural
    (res : 𝒜 →+*ᵍ ℬ) (hres : HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map res (HomogeneousIdeal.irrelevant 𝒜))
    (res' : 𝒜' →+*ᵍ ℬ') (hres' : HomogeneousIdeal.irrelevant ℬ' ≤
      HomogeneousIdeal.map res' (HomogeneousIdeal.irrelevant 𝒜'))
    (θ : 𝒜' →+*ᵍ veroneseGrading 𝒜 d) (hθ : Function.Bijective θ)
    (hgr : ∀ (i : ℕ) (x : A'), θ x ∈ veroneseGrading 𝒜 d i → x ∈ 𝒜' i)
    (θ2 : ℬ' →+*ᵍ veroneseGrading ℬ d) (hθ2 : Function.Bijective θ2)
    (hgr2 : ∀ (i : ℕ) (x : B'), θ2 x ∈ veroneseGrading ℬ d i → x ∈ ℬ' i)
    (hsq : θ2.comp res' = (veroneseMap d res).comp θ) :
    AlgebraicGeometry.Proj.map res hres ≫ (projIso θ hθ hgr).hom =
      (projIso θ2 hθ2 hgr2).hom ≫ AlgebraicGeometry.Proj.map res' hres' := by
  obtain ⟨g2, hg2, hg2'⟩ := exists_gradedInverse θ2 hθ2 hgr2
  have hθ2le := irr_le_map_of_comp θ2 g2 hg2'
  have hφd : HomogeneousIdeal.irrelevant (veroneseGrading ℬ d) ≤
      HomogeneousIdeal.map (veroneseMap d res)
        (HomogeneousIdeal.irrelevant (veroneseGrading 𝒜 d)) := by
    intro x hx
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_map]
    have h1 : x ∈ Ideal.map (θ2 : B' →+* veroneseSubring ℬ d)
        (HomogeneousIdeal.irrelevant ℬ').toIdeal := by
      have := hθ2le hx
      rwa [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_map] at this
    have h2 : Ideal.map (θ2 : B' →+* veroneseSubring ℬ d)
          (HomogeneousIdeal.irrelevant ℬ').toIdeal ≤
        Ideal.map (θ2 : B' →+* veroneseSubring ℬ d) (Ideal.map (res' : A' →+* B')
          (HomogeneousIdeal.irrelevant 𝒜').toIdeal) := by
      apply Ideal.map_mono
      intro y hy
      have := hres' (HomogeneousIdeal.mem_iff.1 hy)
      rwa [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_map] at this
    have h3 : Ideal.map (θ2 : B' →+* veroneseSubring ℬ d) (Ideal.map (res' : A' →+* B')
          (HomogeneousIdeal.irrelevant 𝒜').toIdeal) =
        Ideal.map (veroneseMap d res : veroneseSubring 𝒜 d →+* veroneseSubring ℬ d)
          (Ideal.map (θ : A' →+* veroneseSubring 𝒜 d)
          (HomogeneousIdeal.irrelevant 𝒜').toIdeal) := by
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact congrArg (fun k : 𝒜' →+*ᵍ veroneseGrading ℬ d =>
        (k : A' →+* veroneseSubring ℬ d)) hsq
    have h4 : Ideal.map (θ : A' →+* veroneseSubring 𝒜 d)
          (HomogeneousIdeal.irrelevant 𝒜').toIdeal ≤
        (HomogeneousIdeal.irrelevant (veroneseGrading 𝒜 d)).toIdeal := irr_map_le θ
    exact Ideal.map_mono h4 (h3 ▸ h2 h1)
  rw [projIso_hom θ hθ hgr (irr_le_map_of_comp θ _
        (Classical.choose_spec (exists_gradedInverse θ hθ hgr)).2),
    projIso_hom θ2 hθ2 hgr2 hθ2le]
  rw [← Category.assoc]
  rw [MMP.Proj.map_comp_veroneseProjIso_hom res hres (Fact.out : 0 < d) (veroneseMap d res)
    (fun x => rfl) hφd]
  rw [Category.assoc, Category.assoc]
  congr 1
  rw [← AlgebraicGeometry.Proj.map_comp, ← AlgebraicGeometry.Proj.map_comp]
  exact AlgebraicGeometry.Proj.map_congr hsq.symm _ _

/-- Compatibility of `projIso` with the structure morphisms to `Spec` of the degree-zero part. -/
private theorem projIso_toSpecZero (θ : 𝒜' →+*ᵍ veroneseGrading 𝒜 d) (hθ : Function.Bijective θ)
    (hgr : ∀ (i : ℕ) (x : A'), θ x ∈ veroneseGrading 𝒜 d i → x ∈ 𝒜' i) :
    (projIso θ hθ hgr).hom ≫ AlgebraicGeometry.Proj.toSpecZero 𝒜' =
      AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom
        ((MMP.ProjectiveSpace.NoetherNormalization.veroneseZeroHom 𝒜 d).comp
          θ.gradedZeroRingHom)) := by
  obtain ⟨g2, hg2, hg2'⟩ := exists_gradedInverse θ hθ hgr
  rw [projIso_hom θ hθ hgr (irr_le_map_of_comp θ g2 hg2'), Category.assoc,
    AlgebraicGeometry.Proj.map_toSpecZero,
    ← Category.assoc,
    MMP.ProjectiveSpace.NoetherNormalization.veroneseProjIso_hom_toSpecZero 𝒜 d Fact.out,
    Category.assoc, ← Spec.map_comp]
  rfl

end Iso

section Sit

private theorem heq_eqToHom_app {X : Scheme.{u}} {M N : SheafOfModules X.ringCatSheaf} (h : M = N)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) (x : M.val.obj U) :
    ((eqToHom h).val.app U).hom x ≍ x := by
  subst h
  rfl

private theorem eqToHom_app_map {X : Scheme.{u}} {M N : SheafOfModules X.ringCatSheaf} (h : M = N)
    {U V : (TopologicalSpace.Opens X)ᵒᵖ} (f : U ⟶ V) (x : M.val.obj U) :
    ((eqToHom h).val.app V).hom (ConcreteCategory.hom (M.val.map f) x) =
      ConcreteCategory.hom (N.val.map f) (((eqToHom h).val.app U).hom x) := by
  subst h
  rfl

/-- The identities defining the Veronese subalgebra `A` of `R.algebra`. -/
private structure IsVeronese (R : Situation.{u}) (d : ℕ)
    (A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf) : Prop where
  hd : 0 < d
  hpiece : ∀ n : ℤ, A.piece n = R.algebra.piece (n * d)
  hmul : ∀ (n m : ℤ) (U : (TopologicalSpace.Opens R.base)ᵒᵖ)
      (x : (A.piece n).val.obj U) (x' : (R.algebra.piece (n * d)).val.obj U), x ≍ x' →
      ∀ (y : (A.piece m).val.obj U) (y' : (R.algebra.piece (m * d)).val.obj U), y ≍ y' →
        (A.mul n m).app U x y ≍ (R.algebra.mul (n * d) (m * d)).app U x' y'
  hone : ∀ U, PresheafOfModules.sections.eval A.one U ≍
      PresheafOfModules.sections.eval R.algebra.one U

/-- The situation of the Veronese subalgebra. -/
private abbrev veroneseSit (R : Situation.{u}) (d : ℕ)
    (A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf) (h : IsVeronese R d A) :
    Situation.{u} :=
  Situation.mk R.base A
        (fun i j U a b => by
          have ea : ((A.piece i).val.obj U : Type u) = (R.algebra.piece (i * d)).val.obj U := by
            rw [h.hpiece]
          have eb : ((A.piece j).val.obj U : Type u) = (R.algebra.piece (j * d)).val.obj U := by
            rw [h.hpiece]
          exact ((h.hmul i j U a _ (cast_heq ea a).symm b _ (cast_heq eb b).symm).trans
            (R.mul_comm _ _ U _ _)).trans
              (h.hmul j i U b _ (cast_heq eb b).symm a _ (cast_heq ea a).symm).symm)
        (fun n hn => by
          rw [h.hpiece]
          exact R.negative_isZero _ (Int.mul_neg_of_neg_of_pos hn (by exact_mod_cast h.hd)))
        (fun n => by rw [h.hpiece]; exact R.isQuasicoherent _)

private theorem piece_nat {R : Situation.{u}} {d : ℕ}
    {A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf} (h : IsVeronese R d A) (n : ℕ) :
    A.piece (n : ℤ) = R.algebra.piece ((n * d : ℕ) : ℤ) := by
  rw [h.hpiece, Nat.cast_mul]

/-- The identification of the degree-`n` piece of `A` with the degree-`n * d` piece of `R`. -/
private noncomputable def cl {R : Situation.{u}} {d : ℕ}
    {A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf} (h : IsVeronese R d A)
    (W : R.base.Opens) (n : ℕ) :
    (veroneseSit R d A h).sectionPieces W n →+ R.sectionPieces W (n * d) :=
  ((eqToHom (piece_nat h n)).val.app (Opposite.op W)).hom.toAddMonoidHom

variable {R : Situation.{u}} {d : ℕ} {A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf}

private theorem cl_heq (h : IsVeronese R d A) (W : R.base.Opens) (n : ℕ)
    (x : (veroneseSit R d A h).sectionPieces W n) : cl h W n x ≍ x :=
  heq_eqToHom_app (piece_nat h n) (Opposite.op W) x

private theorem exists_heq (h : IsVeronese R d A) (W : R.base.Opens) (n : ℕ)
    (b : R.sectionPieces W (n * d)) : ∃ a : (veroneseSit R d A h).sectionPieces W n, a ≍ b :=
  ⟨((eqToHom (piece_nat h n).symm).val.app (Opposite.op W)).hom b,
    heq_eqToHom_app (piece_nat h n).symm (Opposite.op W) b⟩

private theorem cl_injective (h : IsVeronese R d A) (W : R.base.Opens) (n : ℕ) :
    Function.Injective (cl h W n) := fun a a' haa =>
  eq_of_heq ((cl_heq h W n a).symm.trans (heq_of_eq haa |>.trans (cl_heq h W n a')))

private theorem of_congr {M : ℕ → Type*} [∀ i, AddCommMonoid (M i)] {i j : ℕ} (hij : i = j)
    {a : M i} {b : M j} (hab : a ≍ b) : DirectSum.of M i a = DirectSum.of M j b := by
  subst hij
  rw [eq_of_heq hab]

private theorem mul_heq_idx (S : Situation.{u}) {i i' j j' : ℤ} (hi : i = i') (hj : j = j')
    (U : (TopologicalSpace.Opens S.base)ᵒᵖ) (a : (S.algebra.piece i).val.obj U)
    (a' : (S.algebra.piece i').val.obj U) (b : (S.algebra.piece j).val.obj U)
    (b' : (S.algebra.piece j').val.obj U) (ha : a ≍ a') (hb : b ≍ b') :
    (S.algebra.mul i j).app U a b ≍ (S.algebra.mul i' j').app U a' b' := by
  subst hi hj
  rw [eq_of_heq ha, eq_of_heq hb]

private theorem smul_heq_idx (S : Situation.{u}) {i j : ℤ} (hij : i = j)
    (U : (TopologicalSpace.Opens S.base)ᵒᵖ) (r : S.base.ringCatSheaf.obj.obj U)
    (a : (S.algebra.piece i).val.obj U) (b : (S.algebra.piece j).val.obj U) (hab : a ≍ b) :
    r • a ≍ r • b := by
  subst hij
  rw [eq_of_heq hab]

private theorem cl_one (h : IsVeronese R d A) (W : R.base.Opens) :
    DirectSum.of (R.sectionPieces W) (0 * d)
      (cl h W 0 (GradedMonoid.GOne.one (A := (veroneseSit R d A h).sectionPieces W))) = 1 := by
  rw [DirectSum.one_def]
  apply of_congr (Nat.zero_mul d)
  refine (cl_heq h W 0 _).trans ?_
  have h1 := Situation.gone_eq_algebra_one (veroneseSit R d A h) W
  have h2 := Situation.gone_eq_algebra_one R W
  refine HEq.trans (heq_of_eq h1) ?_
  refine HEq.trans (h.hone _) ?_
  exact (heq_of_eq h2).symm

private theorem cl_mul (h : IsVeronese R d A) (W : R.base.Opens) {i j : ℕ}
    (a : (veroneseSit R d A h).sectionPieces W i) (b : (veroneseSit R d A h).sectionPieces W j) :
    DirectSum.of (R.sectionPieces W) ((i + j) * d)
        (cl h W (i + j) (GradedMonoid.GMul.mul (A := (veroneseSit R d A h).sectionPieces W) a b)) =
      DirectSum.of (R.sectionPieces W) (i * d) (cl h W i a) *
        DirectSum.of (R.sectionPieces W) (j * d) (cl h W j b) := by
  rw [DirectSum.of_mul_of]
  apply of_congr (Nat.add_mul i j d)
  refine (cl_heq h W _ _).trans ?_
  refine (heq_of_eq (Situation.gmul_eq_algebra_mul (veroneseSit R d A h) W i j a b)).trans ?_
  refine HEq.trans ?_ (heq_of_eq
    (Situation.gmul_eq_algebra_mul R W (i * d) (j * d) (cl h W i a) (cl h W j b))).symm
  have key := h.hmul (i : ℤ) (j : ℤ) (Opposite.op W) a
    (((eqToHom (h.hpiece (i : ℤ))).val.app (Opposite.op W)).hom a)
    (heq_eqToHom_app _ _ a).symm b
    (((eqToHom (h.hpiece (j : ℤ))).val.app (Opposite.op W)).hom b)
    (heq_eqToHom_app _ _ b).symm
  refine key.trans ?_
  exact mul_heq_idx R (Nat.cast_mul i d).symm (Nat.cast_mul j d).symm _ _ _ _ _
    ((heq_eqToHom_app _ _ a).trans (cl_heq h W i a).symm)
    ((heq_eqToHom_app _ _ b).trans (cl_heq h W j b).symm)

/-- The ring homomorphism from the ring of sections of the Veronese subalgebra to that of
`R.algebra`, sending degree `n` to degree `n * d`. -/
private noncomputable def phi (h : IsVeronese R d A) (W : R.base.Opens) :
    (veroneseSit R d A h).sectionRing W →+* R.sectionRing W :=
  DirectSum.toSemiring (fun n => (DirectSum.of (R.sectionPieces W) (n * d)).comp (cl h W n))
    (cl_one h W) (fun {i j} a b => cl_mul h W a b)

private theorem phi_of (h : IsVeronese R d A) (W : R.base.Opens) (n : ℕ)
    (a : (veroneseSit R d A h).sectionPieces W n) :
    phi h W (DirectSum.of _ n a) = DirectSum.of (R.sectionPieces W) (n * d) (cl h W n a) :=
  DirectSum.toSemiring_of _ _ _ _ _

private theorem phi_of_heq (h : IsVeronese R d A) (W : R.base.Opens) (n : ℕ)
    (a : (veroneseSit R d A h).sectionPieces W n) (b : R.sectionPieces W (n * d)) (hab : a ≍ b) :
    phi h W (DirectSum.of _ n a) = DirectSum.of (R.sectionPieces W) (n * d) b := by
  rw [phi_of]
  exact of_congr rfl ((cl_heq h W n a).trans hab)

private theorem phi_apply_mul (h : IsVeronese R d A) (W : R.base.Opens)
    (x : (veroneseSit R d A h).sectionRing W) (m : ℕ) :
    (phi h W x) (m * d) = cl h W m (x m) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n a
    rw [phi_of, DirectSum.of_apply, DirectSum.of_apply]
    by_cases hnm : n = m
    · subst hnm
      simp
    · have : n * d ≠ m * d := fun he => hnm (Nat.eq_of_mul_eq_mul_right h.hd he)
      rw [dif_neg this, dif_neg hnm]
      simp
  · intro x y hx hy
    simp [hx, hy]

private theorem phi_injective (h : IsVeronese R d A) (W : R.base.Opens) :
    Function.Injective (phi h W) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun m => ?_
  have := phi_apply_mul h W x m
  rw [hx] at this
  have h0 : cl h W m (x m) = 0 := by rw [← this]; rfl
  exact (map_eq_zero_iff _ (cl_injective h W m)).1 h0

private theorem phi_mem (h : IsVeronese R d A) (W : R.base.Opens)
    (x : (veroneseSit R d A h).sectionRing W) :
    phi h W x ∈ veroneseSubring (R.sectionRingGrading W) d := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro n a
    rw [phi_of]
    exact mem_veroneseSubring_of_mem _ ⟨_, rfl⟩
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

/-- The graded ring homomorphism from the sections of the Veronese subalgebra to the Veronese
subring of the sections of `R.algebra`. -/
private noncomputable def theta (h : IsVeronese R d A) (W : R.base.Opens) :
    (veroneseSit R d A h).sectionRingGrading W →+*ᵍ
      veroneseGrading (R.sectionRingGrading W) d :=
  { toRingHom := (phi h W).codRestrict (veroneseSubring (R.sectionRingGrading W) d)
      (phi_mem h W)
    map_mem := fun {i x} hx => by
      obtain ⟨a, rfl⟩ := hx
      rw [mem_veroneseGrading]
      show phi h W (DirectSum.of _ i a) ∈ R.sectionRingGrading W (i * d)
      rw [phi_of]
      exact ⟨_, rfl⟩ }

private theorem theta_bijective (h : IsVeronese R d A) (W : R.base.Opens) :
    Function.Bijective (theta h W) := by
  refine ⟨fun x y hxy => phi_injective h W (congrArg Subtype.val hxy), fun y => ?_⟩
  · have hy := y.2
    rw [mem_veroneseSubring_iff] at hy
    have hsub : veroneseSet (R.sectionRingGrading W) d ⊆
        ((phi h W).range.toAddSubgroup : Set (R.sectionRing W)) := by
      intro z hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
      obtain ⟨b, rfl⟩ := hn
      obtain ⟨a, ha⟩ := exists_heq h W n b
      exact ⟨DirectSum.of _ n a, phi_of_heq h W n a b ha⟩
    obtain ⟨x, hx⟩ := (AddSubgroup.closure_le _).2 hsub hy
    exact ⟨x, Subtype.ext hx⟩

private theorem theta_hgr (h : IsVeronese R d A) (W : R.base.Opens) (i : ℕ)
    (x : (veroneseSit R d A h).sectionRing W)
    (hx : theta h W x ∈ veroneseGrading (R.sectionRingGrading W) d i) :
    x ∈ (veroneseSit R d A h).sectionRingGrading W i := by
  rw [mem_veroneseGrading] at hx
  obtain ⟨b, hb⟩ := hx
  obtain ⟨a, ha⟩ := exists_heq h W i b
  have : phi h W (DirectSum.of _ i a) = phi h W x := by
    rw [phi_of_heq h W i a b ha]
    exact hb
  rw [← phi_injective h W this]
  exact ⟨a, rfl⟩

private theorem phi_restrict (h : IsVeronese R d A) {W W' : R.base.Opens} (hle : W ≤ W')
    (x : (veroneseSit R d A h).sectionRing W') :
    R.sectionRingRestrict W W' hle (phi h W' x) =
      phi h W ((veroneseSit R d A h).sectionRingRestrict W W' hle x) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n a
    rw [phi_of]
    show (R.sectionRingStructure.restrict W W' hle) _ =
      phi h W (((veroneseSit R d A h).sectionRingStructure.restrict W W' hle) _)
    rw [Situation.SectionRingStructure.restrict_of, Situation.SectionRingStructure.restrict_of]
    exact (congrArg (DirectSum.of (R.sectionPieces W) (n * d))
      (eqToHom_app_map (piece_nat h n) (CategoryTheory.homOfLE hle).op a).symm).trans
      (phi_of h W n _).symm
  · intro x y hx hy
    simp [hx, hy]

private theorem theta_restrict (h : IsVeronese R d A) {W W' : R.base.Opens} (hle : W ≤ W') :
    (theta h W).comp ((veroneseSit R d A h).gradedSectionRestriction W W' hle) =
      (veroneseMap d (R.gradedSectionRestriction W W' hle)).comp (theta h W') :=
  GradedRingHom.ext fun x => Subtype.ext (phi_restrict h hle x).symm

private theorem coe_baseHom (S : Situation.{u}) (W : S.base.Opens)
    (r : S.base.ringCatSheaf.obj.obj (Opposite.op W)) :
    ((S.baseHom W r : S.sectionRingGrading W 0) : S.sectionRing W) = S.sectionRingBaseMap W r := by
  have := GradedRing.projZeroRingHom'_apply_coe (S.sectionRingGrading W)
    ⟨S.sectionRingBaseMap W r, S.sectionRingBaseMap_mem_zero W r⟩
  exact congrArg Subtype.val this

private theorem theta_base (h : IsVeronese R d A) (W : R.base.Opens)
    (r : R.base.ringCatSheaf.obj.obj (Opposite.op W)) :
    (MMP.ProjectiveSpace.NoetherNormalization.veroneseZeroHom (R.sectionRingGrading W) d)
      ((theta h W).gradedZeroRingHom ((veroneseSit R d A h).baseHom W r)) = R.baseHom W r := by
  apply Subtype.ext
  show phi h W (((veroneseSit R d A h).baseHom W r :
      (veroneseSit R d A h).sectionRingGrading W 0) :
    (veroneseSit R d A h).sectionRing W) = _
  rw [coe_baseHom, coe_baseHom]
  show phi h W ((veroneseSit R d A h).sectionRingStructure.baseMap W r) =
    R.sectionRingStructure.baseMap W r
  rw [Situation.SectionRingStructure.baseMap_apply, Situation.SectionRingStructure.baseMap_apply,
    phi_of]
  apply of_congr (Nat.zero_mul d)
  have hcl : cl h W 0 (r • PresheafOfModules.sections.eval (veroneseSit R d A h).algebra.one
      (Opposite.op W)) = r • cl h W 0 (PresheafOfModules.sections.eval
        (veroneseSit R d A h).algebra.one (Opposite.op W)) :=
    map_smul ((eqToHom (piece_nat h 0)).val.app (Opposite.op W)).hom r _
  rw [hcl]
  exact smul_heq_idx R (by simp) _ r _ _ ((cl_heq h W 0 _).trans (h.hone _))

/-- The isomorphism of the chart `Proj` over an affine open. -/
private noncomputable def chartIso (h : IsVeronese R d A) [Fact (0 < d)]
    (U : ↑R.base.affineOpens) :
    AlgebraicGeometry.Proj (R.sectionRingGrading ↑U) ≅
      AlgebraicGeometry.Proj ((veroneseSit R d A h).sectionRingGrading ↑U) :=
  projIso (theta h ↑U) (theta_bijective h ↑U) (theta_hgr h ↑U)

private noncomputable def chartNatIso (h : IsVeronese R d A) [Fact (0 < d)] :
    R.chartData.functor ≅ (veroneseSit R d A h).chartData.functor :=
  NatIso.ofComponents (fun U => chartIso h U) (by
    intro U V f
    exact projIso_natural (R.gradedSectionRestriction ↑U ↑V (leOfHom f))
      (R.chartData.irrelevant_le (leOfHom f))
      ((veroneseSit R d A h).gradedSectionRestriction ↑U ↑V (leOfHom f))
      ((veroneseSit R d A h).chartData.irrelevant_le (leOfHom f))
      (theta h ↑V) (theta_bijective h ↑V) (theta_hgr h ↑V)
      (theta h ↑U) (theta_bijective h ↑U) (theta_hgr h ↑U)
      (theta_restrict h (leOfHom f)))

private theorem chartIso_toOpen (h : IsVeronese R d A) [Fact (0 < d)] (U : ↑R.base.affineOpens) :
    (chartIso h U).hom ≫ chartToOpen (fun W : ↑R.base.affineOpens =>
        (veroneseSit R d A h).sectionRingGrading ↑W) U
        ((veroneseSit R d A h).chartData.base U) =
      chartToOpen (fun W : ↑R.base.affineOpens => R.sectionRingGrading ↑W) U
        (R.chartData.base U) := by
  have hb : (veroneseSit R d A h).chartData.base U ≫ CommRingCat.ofHom
      ((MMP.ProjectiveSpace.NoetherNormalization.veroneseZeroHom (R.sectionRingGrading ↑U) d).comp
        (theta h ↑U).gradedZeroRingHom) = R.chartData.base U := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact theta_base h ↑U r
  rw [chartToOpen, chartToOpen]
  dsimp only
  unfold chartIso
  rw [← Category.assoc, projIso_toSpecZero, Category.assoc,
    ← Spec.map_comp_assoc, hb]

private theorem exists_iso_aux (h : IsVeronese R d A) :
    ∃ e : R.relativeProj ≅ (veroneseSit R d A h).relativeProj,
      e.hom ≫ Situation.relativeProjToBase _ = R.relativeProjToBase := by
  haveI : Fact (0 < d) := ⟨h.hd⟩
  let e : R.relativeProj ≅ (veroneseSit R d A h).relativeProj :=
    Limits.HasColimit.isoOfNatIso (chartNatIso h)
  refine ⟨e, ?_⟩
  refine Limits.colimit.hom_ext fun U => ?_
  have e1 := (veroneseSit R d A h).chartData.chartι_toBase U
  have e2 := R.chartData.chartι_toBase U
  have e3 := chartIso_toOpen h U
  have e4 : Limits.colimit.ι R.chartData.gluingData.functor U ≫ e.hom =
      (chartNatIso h).hom.app U ≫
        Limits.colimit.ι (veroneseSit R d A h).chartData.gluingData.functor U :=
    Limits.HasColimit.isoOfNatIso_ι_hom _ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (veroneseSit R d A h).relativeProjToBase) e4).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => (chartNatIso h).hom.app U ≫ k) e1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (↑(show ↑R.base.affineOpens from U) : R.base.Opens).ι) e3).trans ?_
  exact e2.symm

end Sit

end MMP.VeroneseIsoAux

namespace MMP

/-- **The relative `Proj` of a Veronese subalgebra** [Stacks, Tag 0B5J]. Let `R` be a relative
`Proj` situation with graded `𝒪_Y`-algebra `𝒜 = R.algebra` over `Y = R.base`, let `d ≥ 1`, and let
`A` be a graded `𝒪_Y`-algebra with `A.piece n = R.algebra.piece (n * d)` whose multiplication and
unit agree with the multiplication and unit of `𝒜`, so that `A` is the Veronese subalgebra
`𝒜^{(d)} = ⨁_k 𝒜_{dk}`. Then `Proj_Y 𝒜 ≅ Proj_Y 𝒜^{(d)}` over `Y`. -/
@[mmp "lem_tzn1_qt_proj_projective_veronese_iso"]
public theorem exists_iso_relativeProj_veronese (R : Situation.{u}) (d : ℕ) (hd : 0 < d)
    (A : SheafOfModules.GradedAlgebra R.base.ringCatSheaf)
    (hpiece : ∀ n : ℤ, A.piece n = R.algebra.piece (n * d))
    (hmul : ∀ (n m : ℤ) (U : (TopologicalSpace.Opens R.base)ᵒᵖ)
      (x : (A.piece n).val.obj U) (x' : (R.algebra.piece (n * d)).val.obj U), x ≍ x' →
      ∀ (y : (A.piece m).val.obj U) (y' : (R.algebra.piece (m * d)).val.obj U), y ≍ y' →
        (A.mul n m).app U x y ≍ (R.algebra.mul (n * d) (m * d)).app U x' y')
    (hone : ∀ U, PresheafOfModules.sections.eval A.one U ≍
      PresheafOfModules.sections.eval R.algebra.one U) :
    ∃ e : R.relativeProj ≅ (Situation.mk R.base A
        (fun i j U a b => by
          have ea : ((A.piece i).val.obj U : Type u) = (R.algebra.piece (i * d)).val.obj U := by
            rw [hpiece]
          have eb : ((A.piece j).val.obj U : Type u) = (R.algebra.piece (j * d)).val.obj U := by
            rw [hpiece]
          exact ((hmul i j U a _ (cast_heq ea a).symm b _ (cast_heq eb b).symm).trans
            (R.mul_comm _ _ U _ _)).trans
              (hmul j i U b _ (cast_heq eb b).symm a _ (cast_heq ea a).symm).symm)
        (fun n hn => by
          rw [hpiece]
          exact R.negative_isZero _ (Int.mul_neg_of_neg_of_pos hn (by exact_mod_cast hd)))
        (fun n => by rw [hpiece]; exact R.isQuasicoherent _)).relativeProj,
      e.hom ≫ Situation.relativeProjToBase _ = R.relativeProjToBase :=
  MMP.VeroneseIsoAux.exists_iso_aux (R := R) (d := d) (A := A) ⟨hd, hpiece, hmul, hone⟩

end MMP
