module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataBaseChange
public import MMP.AlgebraicGeometry.DiagonalizableAction.GradedPieceIdealStable
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.SmoothBaseChange
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.BoundaryAux
import all MMP.AlgebraicGeometry.Toroidal.Torification.ActionBoundary
import all MMP.AlgebraicGeometry.Normalization.BlowupActionLift
import all MMP.AlgebraicGeometry.Toroidal.Torification.SliceThroughClosedPoint

/-!
# The base change of the torific blow-up to the slice is equivariant

Let the split torus `T = Spec k[M]` act on a `k`-scheme `Z`, let `b : Z^tor → Z` be the
normalized blow-up of an ideal sheaf (`normalizedBlowUp`; for the torific blow-up this is the
ideal `torificIdeal`) with an action of `T` for which `b` is equivariant, and let `j : S_0 → Z` be
a normal locally noetherian scheme over `Z` (the slice), stable under the diagonalizable group
`H = Spec k[M ⧸ Λ] ⊆ T`: `H` acts on `S_0` and `j(h · s) = h · j(s)`. Let
`J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)` (`homogeneousSections`) and let `b_0 : S_0^tor → S_0` be the
normalized blow-up of `J`, with an action of `H` for which `b_0` is equivariant.

If `a^tor : T × S_0^tor → Z^tor` completes the cartesian square formed by `id_T × b_0`, `b` and the
action map `a : T × S_0 → Z`, `(t, s) ↦ t · j(s)`, as in
`IsGoodQuotient.exists_isPullback_torificBlowUp_slice`, then `a^tor` is `H`-equivariant:
`a^tor(t, h · s) = h · a^tor(t, s)` for `h ∈ H`, where `H` acts on `Z^tor` through `T`.

## Main results

* `equivariant_of_isPullback_normalizedBlowUp_slice`: the base change `a^tor` of the action map
  to the normalized blow-ups is `H`-equivariant.

## Implementation notes

* The conventions are those of `IsGoodQuotient.exists_isPullback_torificBlowUp_slice`: the torus
  is `Spec k[M]` over `Spec k`, actions are `CategoryTheory.ModObj` structures, equivariance is
  `CategoryTheory.IsModHom`, `T × S` is the product `T ⊗ S` in `Over (Spec k)`, and `ρ : H → T`
  is dual to the quotient map `k[M] → k[M ⧸ Λ]`. The `H`-stability of the slice is the equation
  `ι_0 ∘ act_H = act_T ∘ (ρ × ι_0)` for the inclusion `ι_0 : S_0 → Z`.
* The identity `a^tor(t, h · s) = h · a^tor(t, s)` is stated for all generalized points
  `h, t, s` with a common source `Q`.
* The statement is proved for the normalized blow-up of an arbitrary ideal sheaf on `Z`, an
  arbitrary subgroup `Λ`, arbitrary characters `l̄_j ∈ M ⧸ Λ` and an arbitrary normal locally
  noetherian `Z`-scheme `S_0`, and for every `a^tor` completing the cartesian square; the
  argument uses neither the good quotient nor the specific shape of the slice. In the situation of
  `IsGoodQuotient.exists_isPullback_torificBlowUp_slice` one takes the torific ideal, `Λ` the span
  of the slice characters, `l̄_j = l_j mod Λ` and `S_0` the slice, which is normal because it is
  log smooth.
* [Abramovich–Temkin] work over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629, §4.3–4.4
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section Aux

/-- The group algebra of a finitely generated abelian group over a field of characteristic zero is
smooth: a free subgroup of finite index gives an étale extension of a Laurent polynomial ring. -/
private theorem algebraSmooth_quotient_aux {k : Type u} [Field k] [CharZero k] {M : Type u}
    [AddCommGroup M] [Module.Finite ℤ M] (Λ : AddSubgroup M) :
    Algebra.Smooth k (AddMonoidAlgebra k (M ⧸ Λ)) := by
  classical
  haveI : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  haveI : AddGroup.FG (M ⧸ Λ) :=
    AddGroup.fg_of_surjective (f := QuotientAddGroup.mk' Λ) (QuotientAddGroup.mk'_surjective Λ)
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (M ⧸ Λ)
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite (DirectSum ι fun i ↦ ZMod (p i ^ e i)) :=
    Finite.of_equiv _ (DFinsupp.equivFunOnFintype (β := fun i ↦ ZMod (p i ^ e i))).symm
  set F := DirectSum ι fun i ↦ ZMod (p i ^ e i) with hF
  let j : (Fin n →₀ ℤ) →+ M ⧸ Λ := φ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  have hinj : Function.Injective j := by
    intro a b h
    have := φ.symm.injective h
    simpa using this
  set d := Nat.card F with hd
  have hd0 : d ≠ 0 := Nat.card_pos.ne'
  have hdu : IsUnit (d : k) := (Nat.cast_ne_zero.2 hd0).isUnit
  have hdF : ∀ y : F, d • y = 0 := fun y => card_nsmul_eq_zero'
  have hsplit : ∀ b : M ⧸ Λ, b = φ.symm ((φ b).1, 0) + φ.symm (0, (φ b).2) := by
    intro b
    rw [← map_add]
    simp
  have hdB : ∀ b, d • b ∈ j.range := by
    intro b
    refine ⟨d • (φ b).1, ?_⟩
    have : d • b = φ.symm (d • φ b) := by simp
    rw [this]
    simp [j, Prod.smul_def, hdF]
  have hfin : Finite ((M ⧸ Λ) ⧸ j.range) := by
    refine Finite.of_surjective
      (fun y : F => (QuotientAddGroup.mk (φ.symm (0, y)) : (M ⧸ Λ) ⧸ j.range)) ?_
    intro q
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨(φ b).2, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨(φ b).1, ?_⟩
    have hj : j (φ b).1 = φ.symm ((φ b).1, 0) := by simp [j]
    rw [hj, eq_neg_add_iff_add_eq, add_comm]
    exact (hsplit b).symm
  obtain ⟨-, hE⟩ := Helpers_lem_tsr_ak_isogeny_etale.finite_and_etale_mapDomain (k := k) j d hdu
    hdB (Or.inl ⟨hinj, hfin⟩)
  letI : Algebra (AddMonoidAlgebra k (Fin n →₀ ℤ)) (AddMonoidAlgebra k (M ⧸ Λ)) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k j).toRingHom.toAlgebra
  haveI : IsScalarTower k (AddMonoidAlgebra k (Fin n →₀ ℤ)) (AddMonoidAlgebra k (M ⧸ Λ)) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Etale (AddMonoidAlgebra k (Fin n →₀ ℤ)) (AddMonoidAlgebra k (M ⧸ Λ)) :=
    RingHom.etale_algebraMap.1 hE
  haveI : Algebra.Smooth k (AddMonoidAlgebra k (Fin n →₀ ℤ)) :=
    Helpers_lem_tzn1_qt_drop_units_boundary.algebraSmooth_addMonoidAlgebra_of_free
  exact Algebra.Smooth.comp k (AddMonoidAlgebra k (Fin n →₀ ℤ)) _

private theorem smooth_hom_quotient_aux {k : Type u} [Field k] [CharZero k] {M : Type u}
    [AddCommGroup M] [Module.Finite ℤ M] (Λ : AddSubgroup M) :
    Smooth ((Spec (.of (AddMonoidAlgebra k (M ⧸ Λ)))).asOver (Spec (.of k))).hom := by
  haveI := algebraSmooth_quotient_aux (k := k) Λ
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (M ⧸ Λ)))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

private theorem mem_support_ofIdealTop_comap_aux' {A X : Scheme.{u}} (I₀ : Ideal Γ(X, ⊤))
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

/-- The vanishing locus of the ideal `J = ∏_j 𝒪(X)_{l_j} 𝒪(X)` is stable under the action of the
diagonalizable group. -/
private theorem mem_support_smul_iff_snd_aux {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    {ι : Type*} [Fintype ι] (l : ι → N)
    (p : (((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ⊗ X).left) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := X)).left p ∈ (Scheme.IdealSheafData.ofIdealTop
          (∏ j, Ideal.span (homogeneousSections (l j) X ⊤ : Set Γ(X.left, ⊤)))).support ↔
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left p ∈
        (Scheme.IdealSheafData.ofIdealTop
          (∏ j, Ideal.span (homogeneousSections (l j) X ⊤ : Set Γ(X.left, ⊤)))).support := by
  rw [mem_support_ofIdealTop_comap_aux', mem_support_ofIdealTop_comap_aux',
    map_smul_prod_span_homogeneousSections X l]
  exact Iff.rfl

end Aux

section Core

/-- The normalized blow-up of `X₀` along `J`, as a scheme over the base through `X₀`. -/
private noncomputable abbrev nbOver {S : Scheme.{u}} (X₀ : Over S) (J : X₀.left.IdealSheafData)
    (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) : Over S :=
  Over.mk (normalizedBlowUp J hI₀ ≫ X₀.hom)

/-- The normalized blow-up morphism in the category of schemes over the base. -/
private noncomputable abbrev nbHom {S : Scheme.{u}} (X₀ : Over S) (J : X₀.left.IdealSheafData)
    (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) : nbOver X₀ J hI₀ ⟶ X₀ :=
  Over.homMk (normalizedBlowUp J hI₀)

/-- **Uniqueness of lifts to the base change of a normalized blow-up.** Let `T`, `H` be smooth over
the base and `J` an ideal sheaf on a normal locally noetherian `X₀`. Two morphisms
`H × (T × X₀^tor) ⟶ T × X₀^tor` which agree after `id_T × b₀` coincide, provided their images
in `T × X₀` lie over `V(J)` exactly where the image of the projection does. -/
private theorem ext_nbOver_aux {S : Scheme.{u}} {T H X₀ : Over S} [Smooth T.hom] [Smooth H.hom]
    [IsNormal X₀.left] [IsLocallyNoetherian X₀.left] (J : X₀.left.IdealSheafData)
    (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (g₁ g₂ : (H ⊗ (T ⊗ nbOver X₀ J hI₀)).left ⟶ (T ⊗ nbOver X₀ J hI₀).left)
    (h : g₁ ≫ (T ◁ nbHom X₀ J hI₀).left = g₂ ≫ (T ◁ nbHom X₀ J hI₀).left)
    (hd : ∀ x, (snd T X₀).left ((T ◁ nbHom X₀ J hI₀).left (g₁ x)) ∈ J.support ↔
      (snd T X₀).left ((T ◁ nbHom X₀ J hI₀).left ((snd H (T ⊗ nbOver X₀ J hI₀)).left x)) ∈
        J.support) :
    g₁ = g₂ := by
  haveI : Smooth (snd T X₀).left := Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux T X₀
  haveI : IsNormal (T ⊗ X₀).left := isNormal_of_smooth (snd T X₀).left
  haveI : IsLocallyNoetherian (T ⊗ X₀).left :=
    @LocallyOfFiniteType.isLocallyNoetherian (T ⊗ X₀).left X₀.left (snd T X₀).left inferInstance
      inferInstance
  haveI : IsNormal (nbOver X₀ J hI₀).left := Scheme.isNormal_normalizationScheme _ hI₀
  haveI : Smooth (snd T (nbOver X₀ J hI₀)).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux T _
  haveI : IsNormal (T ⊗ nbOver X₀ J hI₀).left := isNormal_of_smooth (snd T (nbOver X₀ J hI₀)).left
  haveI : Smooth (snd H (T ⊗ nbOver X₀ J hI₀)).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux H _
  haveI : IsNormal (H ⊗ (T ⊗ nbOver X₀ J hI₀)).left :=
    isNormal_of_smooth (snd H (T ⊗ nbOver X₀ J hI₀)).left
  haveI : AlgebraicGeometry.IsReduced (H ⊗ (T ⊗ nbOver X₀ J hI₀)).left := inferInstance
  have hflat : IsPullback (MMP.Resolution.canonicalLift (snd T X₀).left J)
      (blowUpToBase (J.comap (snd T X₀).left)) (blowUpToBase J) (snd T X₀).left :=
    MMP.Resolution.isPullback_canonicalLift_blowUpToBase_of_flat J (snd T X₀).left
  haveI : Smooth (MMP.Resolution.canonicalLift (snd T X₀).left J) :=
    MorphismProperty.of_isPullback (P := @Smooth) hflat.flip inferInstance
  have hK := finite_irreducibleComponents_of_smooth
    (MMP.Resolution.canonicalLift (snd T X₀).left J) hI₀
  obtain ⟨φD, hD⟩ := exists_isPullback_normalizedBlowUp_comap_of_smooth J (snd T X₀).left hI₀ hK
  have hW0 : IsPullback (snd T (nbOver X₀ J hI₀)).left (T ◁ nbHom X₀ J hI₀).left
      (normalizedBlowUp J hI₀) (snd T X₀).left :=
    (Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux T
      (nbHom X₀ J hI₀)).flip
  let e : (T ⊗ nbOver X₀ J hI₀).left ≅
      (blowUp (J.comap (snd T X₀).left)).normalizationScheme hK := hW0.isoIsPullback _ _ hD
  have he2 : e.hom ≫ normalizedBlowUp (J.comap (snd T X₀).left) hK =
      (T ◁ nbHom X₀ J hI₀).left := hW0.isoIsPullback_hom_snd _ _ hD
  have he2' : e.hom ≫ ((blowUp (J.comap (snd T X₀).left)).normalization hK ≫
      blowUpToBase (J.comap (snd T X₀).left)) = (T ◁ nbHom X₀ J hI₀).left := he2
  have hq : IsOpenMap ((snd H (T ⊗ nbOver X₀ J hI₀)).left ≫ e.hom) := by
    haveI : UniversallyOpen (snd H (T ⊗ nbOver X₀ J hI₀)).left := UniversallyOpen.of_flat _
    exact (Scheme.Hom.isOpenEmbedding e.hom).isOpenMap.comp (Scheme.Hom.isOpenMap _)
  have key := ext_of_comp_normalization_aux (X := (T ⊗ X₀).left) (J.comap (snd T X₀).left) hK
    (W := (H ⊗ (T ⊗ nbOver X₀ J hI₀)).left)
    ((snd H (T ⊗ nbOver X₀ J hI₀)).left ≫ e.hom) (g₁ ≫ e.hom) (g₂ ≫ e.hom) hq
    (by rw [Category.assoc, Category.assoc, he2']; exact h)
    (by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
      have hx := (mem_support_comap_aux J (snd T X₀).left
        ((T ◁ nbHom X₀ J hI₀).left (g₁ x))).trans ((hd x).trans
        (mem_support_comap_aux J (snd T X₀).left
          ((T ◁ nbHom X₀ J hI₀).left ((snd H (T ⊗ nbOver X₀ J hI₀)).left x))).symm)
      have e1 : ((g₁ ≫ e.hom) ≫ ((blowUp (J.comap (snd T X₀).left)).normalization hK ≫
          blowUpToBase (J.comap (snd T X₀).left))) x = (T ◁ nbHom X₀ J hI₀).left (g₁ x) := by
        rw [Category.assoc, he2']; rfl
      have e2 : (((snd H (T ⊗ nbOver X₀ J hI₀)).left ≫ e.hom) ≫
          ((blowUp (J.comap (snd T X₀).left)).normalization hK ≫
          blowUpToBase (J.comap (snd T X₀).left))) x =
          (T ◁ nbHom X₀ J hI₀).left ((snd H (T ⊗ nbOver X₀ J hI₀)).left x) := by
        rw [Category.assoc, he2']; rfl
      show (((g₁ ≫ e.hom) ≫ ((blowUp (J.comap (snd T X₀).left)).normalization hK ≫
          blowUpToBase (J.comap (snd T X₀).left))) x) ∉ (J.comap (snd T X₀).left).support ↔
        (((snd H (T ⊗ nbOver X₀ J hI₀)).left ≫ e.hom) ≫
          ((blowUp (J.comap (snd T X₀).left)).normalization hK ≫
          blowUpToBase (J.comap (snd T X₀).left))) x ∉ (J.comap (snd T X₀).left).support
      rw [e1, e2]
      exact not_congr hx)
  exact (cancel_mono e.hom).1 key

/-- The action `(h, (t, s)) ↦ (t, h · s)` of `H` on `T × Y` through the second factor. -/
private noncomputable def actProd {S : Scheme.{u}} (H T Y : Over S) [MonObj H] [ModObj H Y] :
    H ⊗ (T ⊗ Y) ⟶ T ⊗ Y :=
  lift (snd H (T ⊗ Y) ≫ fst T Y)
    (lift (fst H (T ⊗ Y)) (snd H (T ⊗ Y) ≫ snd T Y) ≫ ModObj.smul (M := H) (X := Y))

/-- The map `(h, (t, y)) ↦ ρ(h) · a(t, y)`. -/
private noncomputable def actDiag {S : Scheme.{u}} {H T Y Z : Over S} [MonObj H] [MonObj T]
    [ModObj T Z] (ρ : H ⟶ T) (a : T ⊗ Y ⟶ Z) : H ⊗ (T ⊗ Y) ⟶ Z :=
  lift (fst H (T ⊗ Y) ≫ ρ) (snd H (T ⊗ Y) ≫ a) ≫ ModObj.smul (M := T) (X := Z)

private theorem lift_comp_actProd {S : Scheme.{u}} {H T Y : Over S} [MonObj H] [ModObj H Y]
    {Q : Over S} (h : Q ⟶ H) (t : Q ⟶ T) (s : Q ⟶ Y) :
    lift h (lift t s) ≫ actProd H T Y =
      lift t (lift h s ≫ ModObj.smul (M := H) (X := Y)) := by
  unfold actProd
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, comp_lift]
    simp

private theorem lift_comp_actDiag {S : Scheme.{u}} {H T Y Z : Over S} [MonObj H] [MonObj T]
    [ModObj T Z] (ρ : H ⟶ T) (a : T ⊗ Y ⟶ Z) {Q : Over S} (h : Q ⟶ H) (t : Q ⟶ T)
    (s : Q ⟶ Y) :
    lift h (lift t s) ≫ actDiag ρ a =
      lift (h ≫ ρ) (lift t s ≫ a) ≫ ModObj.smul (M := T) (X := Z) := by
  unfold actDiag
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The two maps `(h, (t, s)) ↦ a(t, h · s)` and `(h, (t, s)) ↦ ρ(h) · a(t, s)` agree after the
projection to `X`, by the commutativity of `T` and the stability of `X₀`. -/
private theorem actProd_comp_eq_actDiag_comp {S : Scheme.{u}} {T H X X₀ Ztor Y : Over S}
    [GrpObj T] [IsCommMonObj T] [MonObj H] [ModObj T X] [ModObj T Ztor] [ModObj H X₀]
    [ModObj H Y] (ρ : H ⟶ T) (ι₀ : X₀ ⟶ X) (b' : Ztor ⟶ X) [IsModHom T b'] (β : Y ⟶ X₀)
    [IsModHom H β]
    (hst : ModObj.smul (M := H) (X := X₀) ≫ ι₀ = (ρ ⊗ₘ ι₀) ≫ ModObj.smul (M := T) (X := X))
    (a : T ⊗ Y ⟶ Ztor) (ha : a ≫ b' = T ◁ β ≫ T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)) :
    actDiag ρ a ≫ b' = (actProd H T Y ≫ T ◁ β) ≫ T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X) := by
  have key := equivariance_identity ρ ι₀ hst (H ⊗ (T ⊗ Y)) (fst H (T ⊗ Y))
    (snd H (T ⊗ Y) ≫ fst T Y) (snd H (T ⊗ Y) ≫ snd T Y ≫ β)
  have e1 : actProd H T Y ≫ T ◁ β =
      lift (snd H (T ⊗ Y) ≫ fst T Y) (lift (fst H (T ⊗ Y)) (snd H (T ⊗ Y) ≫ snd T Y ≫ β) ≫
        ModObj.smul (M := H) (X := X₀)) := by
    unfold actProd
    have hβ : ModObj.smul (M := H) (X := Y) ≫ β = H ◁ β ≫ ModObj.smul (M := H) (X := X₀) :=
      IsModHom.smul_hom (A := H) (f := β)
    rw [lift_whiskerLeft, Category.assoc, hβ, ← Category.assoc (lift _ _), lift_whiskerLeft]
    simp only [Category.assoc]
  have e2 : lift (snd H (T ⊗ Y) ≫ fst T Y) (snd H (T ⊗ Y) ≫ snd T Y ≫ β) =
      snd H (T ⊗ Y) ≫ T ◁ β := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hb' : ModObj.smul (M := T) (X := Ztor) ≫ b' = T ◁ b' ≫ ModObj.smul (M := T) (X := X) :=
    IsModHom.smul_hom (A := T) (f := b')
  rw [e1, key, e2]
  unfold actDiag
  rw [Category.assoc, hb', ← Category.assoc (lift _ _), lift_whiskerLeft]
  simp only [Category.assoc, ha]

/-- The equivariance of the base change of the action map, for abstract data: `T` a commutative
smooth group acting on `X` and on `Z^tor`, `H` a smooth monoid acting on the normal locally
noetherian `X₀` and on its normalized blow-up. -/
private theorem equivariant_core {S : Scheme.{u}} {T H X X₀ Ztor : Over S}
    [GrpObj T] [IsCommMonObj T] [Smooth T.hom] [MonObj H] [Smooth H.hom]
    [ModObj T X] [ModObj T Ztor] [ModObj H X₀] [IsNormal X₀.left] [IsLocallyNoetherian X₀.left]
    (ρ : H ⟶ T) (ι₀ : X₀ ⟶ X) (b' : Ztor ⟶ X) [IsModHom T b']
    (hst : ModObj.smul (M := H) (X := X₀) ≫ ι₀ = (ρ ⊗ₘ ι₀) ≫ ModObj.smul (M := T) (X := X))
    (J : X₀.left.IdealSheafData)
    (hJ : ∀ p : (H ⊗ X₀).left, (ModObj.smul (M := H) (X := X₀)).left p ∈ J.support ↔
      (snd H X₀).left p ∈ J.support)
    (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    [ModObj H (nbOver X₀ J hI₀)] [IsModHom H (nbHom X₀ J hI₀)]
    (a : T ⊗ nbOver X₀ J hI₀ ⟶ Ztor)
    (hpb : IsPullback a.left (T ◁ nbHom X₀ J hI₀).left b'.left
      (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left)
    {Q : Over S} (h : Q ⟶ H) (t : Q ⟶ T) (s : Q ⟶ nbOver X₀ J hI₀) :
    lift t (lift h s ≫ ModObj.smul (M := H) (X := nbOver X₀ J hI₀)) ≫ a =
      lift (h ≫ ρ) (lift t s ≫ a) ≫ ModObj.smul (M := T) (X := Ztor) := by
  classical
  have ha : a ≫ b' = T ◁ nbHom X₀ J hI₀ ≫ T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X) :=
    Over.OverMorphism.ext hpb.w
  have hcomm := actProd_comp_eq_actDiag_comp ρ ι₀ b' (nbHom X₀ J hI₀) hst a ha
  have hcomm' : (actDiag ρ a).left ≫ b'.left =
      (actProd H T (nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀).left ≫
        (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left := congrArg Over.Hom.left hcomm
  let g := hpb.lift (actDiag ρ a).left
    (actProd H T (nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀).left hcomm'
  have hg1 : g ≫ a.left = (actDiag ρ a).left := hpb.lift_fst _ _ _
  have hg2 : g ≫ (T ◁ nbHom X₀ J hI₀).left =
      (actProd H T (nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀).left := hpb.lift_snd _ _ _
  have hgθ : g = (actProd H T (nbOver X₀ J hI₀)).left := by
    refine ext_nbOver_aux (T := T) (H := H) J hI₀ g _ hg2 ?_
    intro x
    let ψ : H ⊗ (T ⊗ nbOver X₀ J hI₀) ⟶ H ⊗ X₀ :=
      lift (fst H (T ⊗ nbOver X₀ J hI₀))
        (snd H (T ⊗ nbOver X₀ J hI₀) ≫ snd T (nbOver X₀ J hI₀) ≫ nbHom X₀ J hI₀)
    have h1 : actProd H T (nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀ ≫ snd T X₀ =
        ψ ≫ ModObj.smul (M := H) (X := X₀) := by
      have hβ : ModObj.smul (M := H) (X := nbOver X₀ J hI₀) ≫ nbHom X₀ J hI₀ =
          H ◁ nbHom X₀ J hI₀ ≫ ModObj.smul (M := H) (X := X₀) :=
        IsModHom.smul_hom (A := H) (f := nbHom X₀ J hI₀)
      unfold actProd
      rw [whiskerLeft_snd, lift_snd_assoc, Category.assoc, hβ, ← Category.assoc (lift _ _),
        lift_whiskerLeft]
      simp only [ψ, Category.assoc]
    have h2 : snd H (T ⊗ nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀ ≫ snd T X₀ =
        ψ ≫ snd H X₀ := by
      simp [ψ]
    have p1 : (snd T X₀).left ((T ◁ nbHom X₀ J hI₀).left (g x)) =
        (ModObj.smul (M := H) (X := X₀)).left (ψ.left x) := by
      have e : (T ◁ nbHom X₀ J hI₀).left (g x) =
          (actProd H T (nbOver X₀ J hI₀) ≫ T ◁ nbHom X₀ J hI₀).left x := by
        rw [← hg2]; rfl
      rw [e]
      exact congrArg (fun m => m.left x) h1
    have p2 : (snd T X₀).left ((T ◁ nbHom X₀ J hI₀).left
        ((snd H (T ⊗ nbOver X₀ J hI₀)).left x)) = (snd H X₀).left (ψ.left x) :=
      congrArg (fun m => m.left x) h2
    rw [p1, p2]
    exact hJ (ψ.left x)
  have key : actProd H T (nbOver X₀ J hI₀) ≫ a = actDiag ρ a :=
    Over.OverMorphism.ext (by rw [Over.comp_left, ← hgθ, hg1])
  calc lift t (lift h s ≫ ModObj.smul (M := H) (X := nbOver X₀ J hI₀)) ≫ a
      = lift h (lift t s) ≫ actProd H T (nbOver X₀ J hI₀) ≫ a := by
        rw [← Category.assoc, lift_comp_actProd]
    _ = lift h (lift t s) ≫ actDiag ρ a := by rw [key]
    _ = _ := lift_comp_actDiag ρ a h t s

end Core

/-- **The base change of the action map to the normalized blow-ups is equivariant.** Let
`T = Spec k[M]` act on `Z`, let `b : Z^tor → Z` be a normalized blow-up with a `T`-action making
`b` equivariant, let `j : S_0 → Z` be a normal locally noetherian `Z`-scheme with an action of
`H = Spec k[M ⧸ Λ]` making `j` equivariant along `ρ : H → T`, and let `b_0 : S_0^tor → S_0` be the
normalized blow-up of `J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)` with an `H`-action making `b_0` equivariant.
If `a^tor : T × S_0^tor → Z^tor` makes the square with `id_T × b_0`, `b` and the action map
`(t, s) ↦ t · j(s)` cartesian, then `a^tor(t, h · s) = ρ(h) · a^tor(t, s)`. -/
@[mmp "lem_tzn1_qt_torific_slice_data_equivariance"]
public theorem equivariant_of_isPullback_normalizedBlowUp_slice {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M]
    {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : Z ⟶ B}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (I : Z.IdealSheafData)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (Λ : AddSubgroup M) {S : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ Z)
    {ι : Type*} [Fintype ι] (lbar : ι → M ⧸ Λ) :
    let T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let X : Over (Spec (.of k)) := Over.mk (f ≫ sB)
    -- the normalized blow-up `b : Z^tor ⟶ Z`
    let b := normalizedBlowUp I hI
    let Ztor : Over (Spec (.of k)) := Over.mk (b ≫ f ≫ sB)
    -- the group `H = Spec k[M ⧸ Λ]` and its morphism `ρ : H ⟶ T`
    let H := (Spec (.of (AddMonoidAlgebra k (M ⧸ Λ)))).asOver (Spec (.of k))
    let ρ : H ⟶ T := (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' Λ)).toRingHom)).asOver
        (Spec (.of k))
    let X₀ : Over (Spec (.of k)) := Over.mk ((j ≫ f) ≫ sB)
    let ι₀ : X₀ ⟶ X := Over.homMk j (Category.assoc j f sB).symm
    -- `b` is `T`-equivariant
    ∀ [ModObj T Ztor] [IsModHom T (Over.homMk b rfl : Ztor ⟶ X)],
    -- `S_0` is `H`-stable: the morphism `ι₀` is equivariant along `ρ`
    ∀ [ModObj H X₀],
      ModObj.smul (M := H) (X := X₀) ≫ ι₀ = (ρ ⊗ₘ ι₀) ≫ ModObj.smul (M := T) (X := X) →
      -- `J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)`, as an ideal sheaf on `S_0`
      let J : S.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
        (∏ i, Ideal.span (homogeneousSections (lbar i) X₀ ⊤ : Set Γ(X₀.left, ⊤)) :
          Ideal Γ(S, ⊤))
      ∀ (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
          (irreducibleComponents U).Finite),
        -- the normalized blow-up `b_0 : S_0^tor ⟶ S_0` of `J`
        let b₀ := normalizedBlowUp J hI₀
        let S₀tor : Over (Spec (.of k)) := Over.mk (b₀ ≫ (j ≫ f) ≫ sB)
        let b₀' : S₀tor ⟶ X₀ := Over.homMk b₀ rfl
        -- `b_0` is `H`-equivariant
        ∀ [ModObj H S₀tor] [IsModHom H b₀'] (a : T ⊗ S₀tor ⟶ Ztor),
          -- the square `a^tor`, `id_T × b_0`, `b`, `a` is cartesian
          IsPullback a.left (T ◁ b₀').left b (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left →
          -- `a^tor(t, h · s) = h · a^tor(t, s)`
          ∀ (Q : Over (Spec (.of k))) (h : Q ⟶ H) (t : Q ⟶ T) (s : Q ⟶ S₀tor),
            lift t (lift h s ≫ ModObj.smul (M := H) (X := S₀tor)) ≫ a =
              lift (h ≫ ρ) (lift t s ≫ a) ≫ ModObj.smul (M := T) (X := Ztor) := by
  intro T X b Ztor H ρ X₀ ι₀ instZ hbm instH hst J hI₀ b₀ S₀tor b₀' instS hb₀ a hpb Q h t s
  haveI : Smooth T.hom := smooth_torus_hom_aux
  haveI : Smooth H.hom := smooth_hom_quotient_aux (k := k) Λ
  haveI : IsNormal X₀.left := inferInstanceAs (IsNormal S)
  haveI : IsLocallyNoetherian X₀.left := inferInstanceAs (IsLocallyNoetherian S)
  letI : ModObj H (nbOver X₀ J hI₀) := instS
  haveI : IsModHom H (nbHom X₀ J hI₀) := hb₀
  exact equivariant_core (T := T) (H := H) (X := X) (X₀ := X₀) (Ztor := Ztor) ρ ι₀
    (Over.homMk b rfl : Ztor ⟶ X) hst J (fun p => mem_support_smul_iff_snd_aux X₀ lbar p) hI₀
    a hpb h t s

end MMP
