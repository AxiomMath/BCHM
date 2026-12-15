module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.UntouchedOpen
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.UntouchedProduct
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre

/-!
# Some centre contains the generic point of the untouched preimage

Let `W_0` be a log smooth `B`-scheme, `ℐ₀ ⊆ 𝒪_{W_0}` an ideal and
`σ = (W_i, T_i, K_i^{1/d_i})_{i < n}` an order reduction of the marked ideal `(ℐ₀, 1)`, with
composites `π_i : W_i ⟶ W_0` of the blow-ups and untouched opens `O_i ⊆ W_i`. If `Z₀ ⊆ V(ℐ₀)`
is a nonempty irreducible closed subset, then at some stage `l < n` the set `π_l⁻¹(Z₀) ∩ O_l` is
irreducible and its generic point lies in the support `V(K_l)` of the centre blown up at that
stage.

## Main results

* `MarkedIdeal.IsOrderReduction.exists_stage_isGenericPoint_mem_support`: some centre of an order
  reduction of `(ℐ₀, 1)` contains the generic point of the untouched preimage of `Z₀`.

## Implementation notes

* A cobordant sequence is an inductive family (`CobordantSequence`), so its stages are reached by
  recursion: extending a sequence ending at `W_i` by `σ_{i+1} : W_{i+1} ⟶ W_i` gives
  `π_{i+1} = σ_{i+1} ≫ π_i`, and the conclusion "for some `l < n`" is the disjunction, over the
  stages `W_l` at which a centre `K_l` is blown up, of the property at `W_l`.
* The set `P = π_l⁻¹(Z₀) ∩ O_l` need not be closed; its generic point is the generic point of its
  closure (`IsGenericPoint η (closure P)`), which is unique since schemes are `T₀`.
* Coherence of `ℐ₀` is not a hypothesis: the argument does not use it.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], proof of the local desingularization proposition
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Torus

private lemma smooth_laurent_alg (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private theorem smooth_gm_hom (k : Type u) [Field k] :
    Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  haveI := smooth_laurent_alg k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

/-- The square exhibiting `R[T;T⁻¹]` as `R ⊗_k k[T;T⁻¹]`. -/
private lemma isPullback_laurent' {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  letI : Algebra k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.algebraAddMonoidAlgebra
  haveI : IsScalarTower k k[T;T⁻¹] R[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    apply LaurentPolynomial.ext
    intro n
    simp [AddMonoidAlgebra.algebraAddMonoidAlgebra]
    split_ifs <;> simp
  haveI : IsScalarTower k R R[T;T⁻¹] := inferInstance
  haveI : Algebra.IsPushout k R k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.instIsPushout
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R k[T;T⁻¹] R[T;T⁻¹])

private lemma irreducibleSpace_of_iso' {X Y : Scheme.{u}} (e : X ≅ Y) [IrreducibleSpace Y] :
    IrreducibleSpace X :=
  Function.Surjective.irreducibleSpace (f := e.inv.base) e.inv.continuous e.inv.surjective

private theorem universallyOpen_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    UniversallyOpen f := by
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  exact UniversallyOpen.of_flat f

private theorem geometricallyIrreducible_id (k : Type u) [Field k] :
    GeometricallyIrreducible (𝟙 (Spec (CommRingCat.of k))) := by
  constructor
  intro K _ y Z fst snd h
  haveI : IsIso snd := h.isIso_snd_of_isIso
  haveI : IrreducibleSpace (Spec (.of K)) := inferInstance
  exact irreducibleSpace_of_iso' (asIso snd)

private lemma isPullback_tensor' {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom := by
  exact IsPullback.of_hasPullback A.hom B.hom

/-- The projection `𝔾ₘ → Spec k` is geometrically irreducible. -/
private theorem geometricallyIrreducible_gm (k : Type u) [Field k] :
    GeometricallyIrreducible ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  show GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  constructor
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have hp := isPullback_laurent' (k := k) (R := K)
  let e : Y ≅ Spec (.of K[T;T⁻¹]) := h.isoIsPullback _ _ hp.flip
  haveI : IsDomain K[T;T⁻¹] := inferInstance
  haveI : IrreducibleSpace (Spec (.of K[T;T⁻¹])) := inferInstance
  exact irreducibleSpace_of_iso' e

/-- The torus `T_n = 𝔾ₘⁿ`. -/
private noncomputable abbrev torusO (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private theorem torus_smooth_geom (k : Type u) [Field k] (n : ℕ) :
    Smooth (torusO k n).X.hom ∧ GeometricallyIrreducible (torusO k n).X.hom := by
  induction n with
  | zero =>
    show Smooth (𝟙 (Spec (CommRingCat.of k))) ∧
      GeometricallyIrreducible (𝟙 (Spec (CommRingCat.of k)))
    exact ⟨inferInstance, geometricallyIrreducible_id k⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    haveI := smooth_gm_hom k
    haveI := geometricallyIrreducible_gm k
    have h : (torusO k (n + 1)).X.hom =
        (fst (torusO k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          (torusO k n).X.hom :=
      (Over.w (fst (torusO k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))).symm
    rw [h]
    haveI h1 : Smooth (fst (torusO k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      MorphismProperty.of_isPullback (P := @Smooth) (isPullback_tensor' _ _).flip ‹_›
    haveI h2 : GeometricallyIrreducible
        (fst (torusO k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
        (isPullback_tensor' _ _).flip ‹_›
    haveI := universallyOpen_of_smooth (fst (torusO k n).X
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left
    haveI := universallyOpen_of_smooth (torusO k n).X.hom
    exact ⟨inferInstance, GeometricallyIrreducible.comp _ _⟩

end Torus

section Blowup

/-- Off the centre, a cobordant blow-up is surjective and its exceptional coordinate is a unit. -/
private theorem cobordantBlowup_off_support {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d) :
    (∀ x : W', σ x ∉ K.support → x ∈ W'.basicOpen s) ∧
      (∀ y : W, y ∉ K.support → ∃ x : W', σ x = y) := by
  obtain ⟨e, he1, he2, -⟩ := hσ.exists_iso_pullback_off_support hd (⊥ : W.IdealSheafData)
  set Wo : W.Opens := K.support.compl with hWo
  constructor
  · intro x hx
    have hxW : x ∈ σ ⁻¹ᵁ Wo := hx
    have hu : IsUnit ((σ ⁻¹ᵁ Wo).ι.appTop s) := IsUnit.of_mul_eq_one _ he2
    have h1 : (σ ⁻¹ᵁ Wo).ι ⁻¹ᵁ W'.basicOpen s = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hu
    have h2 : (⟨x, hxW⟩ : (σ ⁻¹ᵁ Wo).toScheme) ∈
        (σ ⁻¹ᵁ Wo).ι ⁻¹ᵁ W'.basicOpen s := by
      rw [h1]; trivial
    exact h2
  · intro y hy
    haveI : Surjective (σ ∣_ Wo) := by
      rw [← he1]
      infer_instance
    obtain ⟨x', hx'⟩ := (σ ∣_ Wo).surjective (⟨y, hy⟩ : Wo.toScheme)
    refine ⟨x'.1, ?_⟩
    calc σ x'.1 = ((σ ⁻¹ᵁ Wo).ι ≫ σ) x' := rfl
      _ = (σ ∣_ Wo ≫ Wo.ι) x' := by rw [morphismRestrict_ι]
      _ = Wo.ι ((σ ∣_ Wo) x') := rfl
      _ = y := by rw [hx']; rfl

end Blowup

section LogOrder

private theorem stalk_eq_stalkIdeal' {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = I.stalkIdeal x := by
  unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
  rw [iSup_subtype']
  rfl

private theorem stalk_eq_top_iff' {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [stalk_eq_stalkIdeal', I.stalkIdeal_eq_top_iff]

private theorem stalk_mono' {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    IdealSheafData.stalk I x ≤ IdealSheafData.stalk J x := by
  unfold IdealSheafData.stalk
  exact iSup_mono fun U ↦ iSup_mono fun hs ↦ Ideal.map_mono (h U)

private theorem logDerivativeIdeal_zero_le {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) : logDerivativeIdeal f DW 0 I ≤ I := by
  unfold logDerivativeIdeal
  refine sInf_le ?_
  intro W₀ l hl _ V g hg
  have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  subst this
  exact hg

/-- A point of the support of `ℐ` has logarithmic order at least one. -/
private theorem one_le_logOrder_of_mem_support {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) (x : W) (hx : x ∈ I.support) : (1 : ℕ∞) ≤ logOrder f DW I x := by
  unfold logOrder
  refine le_iInf₂ fun a ha => ?_
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exfalso
    have h1 := stalk_mono' (logDerivativeIdeal_zero_le f DW I) x
    rw [ha] at h1
    exact ((stalk_eq_top_iff' I x).1 (top_le_iff.1 h1)) hx
  · exact_mod_cast h

end LogOrder

section Colon

/-- Where `t` does not vanish, the ideal quotient `(A : (t))` has the same support as `A`. -/
private theorem mem_support_idealColon {X : Scheme.{u}} (A : X.IdealSheafData) (t : Γ(X, ⊤))
    (x : X) (hx : x ∈ X.basicOpen t) (hA : x ∈ A.support) :
    x ∈ (Resolution.idealColon A
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))).support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx (X.basicOpen t).isOpen
  let V : X.affineOpens := ⟨U, hU⟩
  have hunit : IsUnit ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom t) := by
    have hUle' : U ≤ X.basicOpen t := hUle
    have h1 : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom t) :=
      X.toRingedSpace.isUnit_res_basicOpen t
    have h2 := h1.map (X.presheaf.map (homOfLE hUle').op).hom
    convert h2 using 1
    simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hxU] at hA ⊢
  rw [Scheme.mem_zeroLocus_iff] at hA ⊢
  intro f hf
  have hf' := Scheme.IdealSheafData.ideal_ofIdeals_le _ V hf
  rw [Submodule.mem_colon] at hf'
  have hmem : (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom t ∈
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).ideal V := by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have hfA := hf' _ hmem
  rw [smul_eq_mul] at hfA
  exact hA f ((Ideal.mul_unit_mem_iff_mem _ hunit).1 hfA)

end Colon

section Sequence

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
  {DX : X.IdealSheafData}
  {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
    (Over.mk (fX ≫ sB))}
  {s : Fin n → Γ(X, ⊤)}

/-- The composite `π_n : W_n ⟶ W_0` of the blow-ups of a cobordant sequence. -/
private noncomputable def piOf (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The stagewise property of the statement, with the composite `π_l`. -/
private noncomputable abbrev stageRec (Z₀ : Set W)
    (S : CobordantSequence sB DB f DW n X fX DX act s) : (X ⟶ W) × Prop :=
  CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
    (fun _ ↦ (𝟙 W, False))
    (fun {_ Y _ _ _ _} S' K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∨
        let P : Set Y := ih.1.base ⁻¹' Z₀ ∩ (S'.untouchedOpen : Set Y)
        IsIrreducible P ∧ ∃ η : Y, IsGenericPoint η (closure P) ∧ η ∈ (K.support : Set Y)))
    S

private theorem stageRec_fst (Z₀ : Set W) (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (stageRec Z₀ S).1 = piOf S := by
  induction S with
  | nil hW => rfl
  | snoc S K d hK comap_K comap_wsi σ s act' hcb smul_comp smul_s hX' hact' ih =>
    exact congrArg (σ ≫ ·) ih

/-- On the untouched open, the transform of `ℐ` has support containing the preimage of `V(ℐ)`. -/
private theorem mem_support_transform (I₀ : W.IdealSheafData) (a : ℕ)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∀ x : X, x ∈ (S.untouchedOpen : Set X) → piOf S x ∈ I₀.support →
      x ∈ (S.transform I₀ a).support := by
  induction S with
  | nil hW => intro x _ hx; exact hx
  | snoc S K d hK comap_K comap_wsi σ s act' hcb smul_comp smul_s hX' hact' ih =>
    intro x hxO hxI
    letI inst := hcb.choose
    have hCB := hcb.choose_spec.2
    have hxO' : σ x ∈ (S.untouchedOpen ⊓ K.support.compl : _) := hxO
    have hσx : σ x ∉ K.support := hxO'.2
    have h1 := ih (σ x) hxO'.1 hxI
    have hs := (cobordantBlowup_off_support hCB hK.pos).1 x hσx
    show x ∈ (cobordantControlledTransform σ s (S.transform I₀ a) a).support
    unfold cobordantControlledTransform
    refine mem_support_idealColon _ (s ^ a) x ?_ ?_
    · rw [Scheme.mem_basicOpen _ (U := ⊤) _ x trivial] at hs ⊢
      simpa [map_pow] using hs.pow a
    · rw [Scheme.IdealSheafData.support_comap]
      exact h1

/-- The preimage in the untouched open of an irreducible set is irreducible, once nonempty: the
untouched open is `S_n × T_n`, and `T_n` is geometrically irreducible. -/
private theorem isIrreducible_preimage_inter_untouched {Z₀ : Set W} (hZ : IsIrreducible Z₀)
    (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hne : ∃ x : X, x ∈ (S.untouchedOpen : Set X) ∧ piOf S x ∈ Z₀) :
    IsIrreducible ((piOf S).base ⁻¹' Z₀ ∩ (S.untouchedOpen : Set X)) := by
  obtain ⟨Sn, j, hj1, hj2, hj3, -⟩ :=
    CobordantSequence.exists_isOpenImmersion_untouchedOpen_tensor S
  have hj3' : j.left ≫ piOf S =
      (fst (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).left ≫ Sn.ι := hj3
  have hF1 : GeometricallyIrreducible
      (fst (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
      (isPullback_tensor' (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).flip
      (torus_smooth_geom k n).2
  have hF2 : Smooth (fst (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (isPullback_tensor' (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).flip
      (torus_smooth_geom k n).1
  haveI := universallyOpen_of_smooth (fst (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).left
  set F := (fst (Over.mk (Sn.ι ≫ f ≫ sB)) (torusO k n).X).left with hF
  have hcomm : ∀ q, piOf S (j.left q) = Sn.ι (F q) := fun q =>
    congrArg (fun g : _ ⟶ W => g.base q) hj3'
  obtain ⟨y, hyO, hyZ⟩ := hne
  rw [← hj2] at hyO
  obtain ⟨q, rfl⟩ := hyO
  have hZS : IsIrreducible (Sn.ι.base ⁻¹' Z₀) := by
    refine ⟨⟨F q, ?_⟩, hZ.2.preimage Sn.ι.isOpenEmbedding⟩
    show Sn.ι (F q) ∈ Z₀
    rw [← hcomm]
    exact hyZ
  have hirrF := Scheme.Hom.isIrreducible_preimage F (Scheme.Hom.isOpenMap F) hZS
  have himg : (piOf S).base ⁻¹' Z₀ ∩ (S.untouchedOpen : Set X) =
      j.left.base '' (F.base ⁻¹' (Sn.ι.base ⁻¹' Z₀)) := by
    ext p
    constructor
    · rintro ⟨hpZ, hpO⟩
      rw [← hj2] at hpO
      obtain ⟨q', rfl⟩ := hpO
      refine ⟨q', ?_, rfl⟩
      show Sn.ι (F q') ∈ Z₀
      rw [← hcomm]
      exact hpZ
    · rintro ⟨q', hq', rfl⟩
      refine ⟨?_, ?_⟩
      · show piOf S (j.left q') ∈ Z₀
        rw [hcomm]
        exact hq'
      · rw [← hj2]
        exact ⟨q', rfl⟩
  rw [himg]
  exact hirrF.image _ j.left.continuous.continuousOn

/-- Either the untouched open still meets the preimage of `Z₀`, or some stage already satisfies the
conclusion. -/
private theorem exists_untouched_or_stage {Z₀ : Set W} (hZ₀ : IsClosed Z₀)
    (hZ₀irr : IsIrreducible Z₀)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (∃ x : X, x ∈ (S.untouchedOpen : Set X) ∧ piOf S x ∈ Z₀) ∨ (stageRec Z₀ S).2 := by
  induction S with
  | nil hW =>
    left
    obtain ⟨z, hz⟩ := hZ₀irr.nonempty
    exact ⟨z, trivial, hz⟩
  | snoc S K d hK comap_K comap_wsi σ s act' hcb smul_comp smul_s hX' hact' ih =>
    letI inst := hcb.choose
    have hCB := hcb.choose_spec.2
    rcases ih with ⟨y, hyO, hyZ⟩ | hF
    · by_cases hex : ∃ x, x ∈ ((S.snoc K d hK comap_K comap_wsi σ s act' hcb smul_comp smul_s
          hX' hact').untouchedOpen : Set _) ∧
          piOf (S.snoc K d hK comap_K comap_wsi σ s act' hcb smul_comp smul_s hX' hact') x ∈ Z₀
      · exact Or.inl hex
      · right
        refine Or.inr ?_
        intro P
        have hP : P = (piOf S).base ⁻¹' Z₀ ∩ (S.untouchedOpen : Set _) := by
          simp only [P, stageRec_fst]
        have hirr : IsIrreducible P := by
          rw [hP]
          exact isIrreducible_preimage_inter_untouched hZ₀irr S ⟨y, hyO, hyZ⟩
        have hyP : y ∈ P := by
          rw [hP]
          exact ⟨hyZ, hyO⟩
        refine ⟨hirr, hirr.genericPoint, hirr.isGenericPoint_genericPoint_closure, ?_⟩
        by_contra hηK
        apply hex
        set η := hirr.genericPoint with hη
        have hgen : IsGenericPoint η (closure P) := hirr.isGenericPoint_genericPoint_closure
        have hηO : η ∈ (S.untouchedOpen : Set _) := by
          rw [hgen.mem_open_set_iff S.untouchedOpen.isOpen]
          exact ⟨y, subset_closure hyP, hyO⟩
        have hηZ : piOf S η ∈ Z₀ := by
          have hcl : closure P ⊆ (piOf S).base ⁻¹' Z₀ := by
            refine closure_minimal ?_ (hZ₀.preimage (piOf S).continuous)
            rw [hP]
            exact Set.inter_subset_left
          exact hcl hgen.mem
        obtain ⟨x, hx⟩ := (cobordantBlowup_off_support hCB hK.pos).2 η hηK
        refine ⟨x, ?_, ?_⟩
        · show σ x ∈ (S.untouchedOpen ⊓ K.support.compl : _)
          rw [hx]
          exact ⟨hηO, hηK⟩
        · show piOf S (σ x) ∈ Z₀
          rw [hx]
          exact hηZ
    · exact Or.inr (Or.inl hF)

end Sequence

/-- **Some centre contains the generic point of the untouched preimage.** If the cobordant
sequence `S` on the log smooth `B`-scheme `W` is an order reduction of `(ℐ₀, 1)` and `Z₀ ⊆ V(ℐ₀)`
is an irreducible closed subset, then at some stage `W_l` (`l < n`) blown up along the centre
`K_l^{1/d_l}`, the set `π_l⁻¹(Z₀) ∩ O_l` is irreducible and its generic point lies in `V(K_l)`;
here `π_l : W_l ⟶ W` is the composite of the blow-ups and `O_l` the untouched open. -/
@[mmp "lem_tzn1_al_local_desingularization_first_centre"]
public theorem MarkedIdeal.IsOrderReduction.exists_stage_isGenericPoint_mem_support {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {I₀ : W.IdealSheafData} (hS : MarkedIdeal.IsOrderReduction (⟨I₀, 1⟩ : MarkedIdeal W) S)
    {Z₀ : Set W} (hZ₀ : IsClosed Z₀) (hZ₀irr : IsIrreducible Z₀)
    (hZ₀I : Z₀ ⊆ (I₀.support : Set W)) :
    (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, False))
      (fun {_ Y _ _ _ _} S' K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∨
          -- `P = π_l⁻¹(Z₀) ∩ O_l` on the stage `W_l = Y`, with centre `K = K_l`
          let P : Set Y := ih.1.base ⁻¹' Z₀ ∩ (S'.untouchedOpen : Set Y)
          IsIrreducible P ∧ ∃ η : Y, IsGenericPoint η (closure P) ∧ η ∈ (K.support : Set Y)))
      S).2 := by
  rcases exists_untouched_or_stage hZ₀ hZ₀irr S with ⟨x, hxO, hxZ⟩ | h
  · exfalso
    have hxI := mem_support_transform I₀ 1 S x hxO (hZ₀I hxZ)
    have h1 := one_le_logOrder_of_mem_support fX DX (S.transform I₀ 1) x hxI
    have h2 : x ∈ (MarkedIdeal.transform (⟨I₀, 1⟩ : MarkedIdeal W) S).logSupport fX DX := by
      show (((1 : ℕ) : ℕ∞)) ≤ logOrder fX DX (S.transform I₀ 1) x
      exact_mod_cast h1
    rw [hS.2] at h2
    exact h2
  · exact h

end MMP

end
