module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothChartAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ToroidalChart
import all MMP.AlgebraicGeometry.Toroidal.Chart.Rank

/-!
# Slices of a cobordant sequence have the original dimension

Let `(W_0, D_{W_0}, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero all of
whose toroidal charts (`ToroidalChartOverBase`) have relative logarithmic dimension
(`ToroidalChartOverBase.relativeLogDimension`) at most `n`. Let `(W_i, T_i)` be the last stage of
a cobordant sequence of length `i` on `W_0` (`CobordantSequence`), with `T_i = 𝔾ₘ^i`, and let
`ρ : T_i × S → W_i` be a slice chart (`SliceChart`). Then every toroidal chart of the slice `S`
has relative logarithmic dimension at most `n`.

The relative logarithmic dimension of a chart at a point is the fibre rank of the sheaf of
logarithmic derivations there. It is invariant under étale maps, grows by `c` under a smooth map of
relative dimension `c` pulling the boundary back, and grows by one under a cobordant blow-up; so it
is at most `n + i` on `W_i`, equal on `T_i × S` and `W_i`, and `i` larger on `T_i × S` than on
`S`.

## Main results

* `CobordantSequence.relativeLogDimension_le_of_sliceChart`: the toroidal charts of the slice of
  a slice chart of the last stage of a cobordant sequence have relative logarithmic dimension at
  most the bound on `W_0`.

## Implementation notes

* The bound `n` is an integer, as in the classes `𝒞_n` of `IsLogOrderReductionFunctor`. Log
  smoothness of `W_0` is carried by the cobordant sequence (its constructor `nil`).
* The torus `T_i` and its action on `W_i` are those of the cobordant sequence, and the slice chart
  is taken for that action.
* Włodarczyk works over `ℂ`; characteristic zero is what the identification of the relative
  logarithmic dimension with the fibre rank of the logarithmic derivations needs.
* The proof compares toroidal charts directly. By the rank formula, all toroidal charts of a log
  smooth scheme at a point have the same relative logarithmic dimension. A chart of an étale
  scheme over `W` gives a chart of `W` with the same dimension (composition), and a chart of `W`
  gives one of every étale `W`-scheme (base change). The product with `𝔾ₘ` raises the dimension by
  one (the number of extra coordinates), and so does a cobordant blow-up, off its centre because
  the blow-up is a product with `𝔾ₘ`, and on the centre because the group completion of the model
  monoid is `Qᵍᵖ ⊕ ℤ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  LaurentPolynomial

universe u

namespace MMP

section SliceDim

variable {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}

/-- A toroidal chart of an étale `Y'`-scheme is a chart of the target. -/
private theorem exists_chart_of_comp_etale {Y Y' : Scheme.{u}} {f : Y ⟶ B} {D : Y.IdealSheafData}
    (ρ : Y' ⟶ Y) [Etale ρ] {f' : Y' ⟶ B} (hf : ρ ≫ f = f') {D' : Y'.IdealSheafData}
    (hD : D.comap ρ = D') {y' : Y'} {w : Y} (hw : ρ.base y' = w)
    (c : ToroidalChartOverBase sB DB f' D' y') :
    ∃ c' : ToroidalChartOverBase sB DB f D w,
      c'.relativeLogDimension = c.relativeLogDimension := by
  subst hf hD hw
  haveI := c.etale_φ
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB f D (ρ.base y') c.V c.r c.u c.isBaseChart
    c.Q _ _ c.θ c.injective_gp c.not_isAddUnit c.m c.U (c.φ ≫ ρ) inferInstance ?_ ?_ c.ψ
    c.etale_ψ ?_ ?_, rfl⟩
  · obtain ⟨z, hz⟩ := c.mem_range
    exact ⟨z, by simp [hz]⟩
  · rw [Category.assoc]
    exact c.range_subset
  · rw [Category.assoc]
    exact c.pr_comp_ψ
  · rw [Scheme.IdealSheafData.comap_comp D c.φ ρ]
    exact c.comap_eq

/-- A toroidal chart pulls back along an étale morphism. -/
private theorem exists_chart_of_pullback_etale {Y Y' : Scheme.{u}} {f : Y ⟶ B}
    {D : Y.IdealSheafData} (ρ : Y' ⟶ Y) [Etale ρ] {f' : Y' ⟶ B} (hf : f' = ρ ≫ f) {y' : Y'}
    {w : Y} (hw : ρ.base y' = w) (c : ToroidalChartOverBase sB DB f D w) :
    ∃ c' : ToroidalChartOverBase sB DB f' (D.comap ρ) y',
      c'.relativeLogDimension = c.relativeLogDimension := by
  subst hf hw
  haveI := c.etale_φ
  haveI := c.etale_ψ
  have hcond := pullback.condition (f := c.φ) (g := ρ)
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB (ρ ≫ f) (D.comap ρ) y' c.V c.r c.u
    c.isBaseChart c.Q _ _ c.θ c.injective_gp c.not_isAddUnit c.m (pullback c.φ ρ)
    (pullback.snd c.φ ρ) inferInstance ?_ ?_ (pullback.fst c.φ ρ ≫ c.ψ) inferInstance ?_ ?_,
    rfl⟩
  · obtain ⟨x, hx⟩ := c.mem_range
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.φ) (g := ρ) x y' hx
    exact ⟨z, hz⟩
  · rintro _ ⟨z, rfl⟩
    have : (pullback.snd c.φ ρ ≫ ρ ≫ f) = pullback.fst c.φ ρ ≫ c.φ ≫ f := by
      rw [← Category.assoc, ← hcond, Category.assoc]
    rw [this]
    exact c.range_subset ⟨(pullback.fst c.φ ρ).base z, by simp [Scheme.Hom.comp_apply]⟩
  · rw [Category.assoc, c.pr_comp_ψ, ← Category.assoc, hcond, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← hcond, Scheme.IdealSheafData.comap_comp,
      c.comap_eq, ← Scheme.IdealSheafData.comap_comp]

/-- Passing to the reduced boundary does not change the chart. -/
private theorem exists_chart_radical {W : Scheme.{u}} {f : W ⟶ B} {D : W.IdealSheafData}
    {w : W} (c : ToroidalChartOverBase sB DB f D w) :
    ∃ c' : ToroidalChartOverBase sB DB f D.radical w,
      c'.relativeLogDimension = c.relativeLogDimension := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB f D.radical w c.V c.r c.u c.isBaseChart
    c.Q _ _ c.θ c.injective_gp c.not_isAddUnit c.m c.U c.φ c.etale_φ c.mem_range
    c.range_subset c.ψ c.etale_ψ c.pr_comp_ψ ?_, rfl⟩
  have h := c.comap_eq
  rw [← Scheme.IdealSheafData.comap_comp] at h
  rw [← Scheme.IdealSheafData.comap_comp]
  exact Helpers_lem_tzn1_strict_smooth_chart.radical_comap_eq_of_comap_eq D
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := c.Q))))).base)ᶜ, isClosed_closure⟩ c.φ _ h

/-- The number of functions of a base chart is at most the rank of the group completion. -/
private theorem r_le_finrank {W : Scheme.{u}} {f : W ⟶ B} {D : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f D w) :
    c.r ≤ Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) := by
  obtain ⟨hfin, hfree⟩ := free_finite_grothendieck c.Q
  haveI := hfin
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).toIntLinearMap) c.injective_gp
  rw [finrank_grothendieck_finsupp_nat] at h
  simpa using h

/-- All toroidal charts of a log smooth scheme at a point have the same relative logarithmic
dimension. -/
private theorem relativeLogDimension_eq_of_isLogSmoothOver [CharZero k] {W : Scheme.{u}}
    {f : W ⟶ B} {D : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f D) {w : W}
    (c c' : ToroidalChartOverBase sB DB f D w) :
    c.relativeLogDimension = c'.relativeLogDimension := by
  obtain ⟨A, hA, hw, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (U := ⊤) (x := w) trivial
  exact (c.relativeLogDimension_eq_finrank_logDerivations hW ⟨A, hA⟩ hw).trans
    (c'.relativeLogDimension_eq_finrank_logDerivations hW ⟨A, hA⟩ hw).symm

private lemma appTop_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- The inclusion `𝔾ₘ → 𝔸¹` is étale. -/
private theorem etale_jG (k : Type u) [Field k] :
    Etale (AffineSpace.homOfVector (S := Spec (.of k)) (n := ULift.{u} (Fin 1))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (fun _ => (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) := by
  let φ' : MvPolynomial (ULift.{u} (Fin 1)) k →+* k[T;T⁻¹] :=
    (MvPolynomial.eval₂Hom (algebraMap k k[T;T⁻¹]) (fun _ => (T 1 : k[T;T⁻¹])))
  have h1 : AffineSpace.homOfVector (S := Spec (.of k)) (n := ULift.{u} (Fin 1))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (fun _ => (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) =
      Spec.map (CommRingCat.ofHom φ') ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
        ← Spec.map_comp]
      congr 2
      refine RingHom.ext fun a => ?_
      change algebraMap k k[T;T⁻¹] a = φ' (MvPolynomial.C a)
      simp [φ']
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply, AffineSpace.SpecIso_inv_appTop_coord, appTop_specMap_inv']
      simp [φ']
  rw [h1]
  haveI : Etale (Spec.map (CommRingCat.ofHom φ')) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    let e : MvPolynomial (ULift.{u} (Fin 1)) k ≃ₐ[k] Polynomial k :=
      (MvPolynomial.renameEquiv k
        (Equiv.equivPUnit (ULift.{u} (Fin 1)) : ULift.{u} (Fin 1) ≃ PUnit.{u + 1})).trans
        (MvPolynomial.pUnitAlgEquiv k)
    have h2 : φ' = (algebraMap (Polynomial k) k[T;T⁻¹]).comp e.toRingEquiv.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [φ', e]
      · simp [φ', e]
    show φ'.Etale
    rw [h2]
    haveI : Algebra.Etale (Polynomial k) k[T;T⁻¹] :=
      Algebra.Etale.of_isLocalizationAway (Polynomial.X : Polynomial k)
    have := RingHom.Etale.respectsIso
    exact this.right _ _ ((RingHom.etale_algebraMap).2 inferInstance)
  infer_instance

/-- For `Y' = Y ×_k 𝔾ₘ`, the morphism `Y' → 𝔸¹_Y` given by the projection and the coordinate of
`𝔾ₘ` is étale. -/
private theorem etale_homOfVector_of_isPullback {Y Y' : Scheme.{u}} (q : Y ⟶ Spec (.of k))
    (p1 : Y' ⟶ Y) (p2 : Y' ⟶ Spec (.of k[T;T⁻¹]))
    (hP : IsPullback p1 p2 q (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :
    Etale (AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) p1
      (fun _ => p2.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))) := by
  set h := AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) p1
      (fun _ => p2.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) with hh
  set jG := AffineSpace.homOfVector (S := Spec (.of k)) (n := ULift.{u} (Fin 1))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (fun _ => (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) with hjG
  have e1 : jG ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := AffineSpace.homOfVector_over _ _
  have e2 : h ≫ 𝔸(ULift.{u} (Fin 1); Y) ↘ Y = p1 := AffineSpace.homOfVector_over _ _
  have hcomm : p2 ≫ jG = h ≫ AffineSpace.map (ULift.{u} (Fin 1)) q := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, e1, Category.assoc, AffineSpace.map_over, ← Category.assoc, e2]
      exact hP.w.symm
    · intro i
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, AffineSpace.map_appTop_coord, hh, hjG,
        AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
  have hsq : IsPullback h p2 (AffineSpace.map (ULift.{u} (Fin 1)) q) jG := by
    refine IsPullback.of_right ?_ hcomm.symm (AffineSpace.isPullback_map q).flip
    rw [e1, e2]
    exact hP
  exact MorphismProperty.of_isPullback hsq.flip (etale_jG k)

/-- The base change along `φ : U → Y` of an étale `homOfVector` to `𝔸¹_Y` is étale. -/
private theorem etale_pullback_homOfVector {Y Y' U : Scheme.{u}} (φ : U ⟶ Y) (p1 : Y' ⟶ Y)
    (v : Γ(Y', ⊤))
    [Etale (AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) p1 (fun _ => v))] :
    Etale (AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) (pullback.fst φ p1)
      (fun _ => (pullback.snd φ p1).appTop v)) := by
  set h := AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) p1 (fun _ => v) with hh
  have hcond := pullback.condition (f := φ) (g := p1)
  set g₀ : pullback φ p1 ⟶ 𝔸(ULift.{u} (Fin 1); U) :=
    AffineSpace.homOfVector (pullback.fst φ p1) (fun _ => (pullback.snd φ p1).appTop v)
    with hg₀def
  have hg₀U : g₀ ≫ 𝔸(ULift.{u} (Fin 1); U) ↘ U = pullback.fst φ p1 :=
    AffineSpace.homOfVector_over _ _
  have hh_over : h ≫ 𝔸(ULift.{u} (Fin 1); Y) ↘ Y = p1 := AffineSpace.homOfVector_over _ _
  have hcomm : pullback.snd φ p1 ≫ h = g₀ ≫ AffineSpace.map (ULift.{u} (Fin 1)) φ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc g₀, hg₀U,
        hh_over]
      exact hcond.symm
    · intro i
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, AffineSpace.map_appTop_coord, hh, hg₀def,
        AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
  have hg₀ : IsPullback g₀ (pullback.snd φ p1) (AffineSpace.map (ULift.{u} (Fin 1)) φ) h := by
    refine IsPullback.of_right ?_ hcomm.symm (AffineSpace.isPullback_map φ).flip
    rw [hg₀U, hh_over]
    exact IsPullback.of_hasPullback φ p1
  exact MorphismProperty.of_isPullback hg₀.flip inferInstance

/-- **Product with `𝔾ₘ`.** If `Y' = Y ×_k 𝔾ₘ` and `c` is a toroidal chart of `(Y, D, f)` at the
image of `y'`, then `(Y', p₁⁻¹ D, p₁ ∘ f)` has a toroidal chart at `y'` of relative logarithmic
dimension one larger. -/
private theorem exists_chart_prod {Y Y' : Scheme.{u}} {f : Y ⟶ B} {D : Y.IdealSheafData}
    (p1 : Y' ⟶ Y) (p2 : Y' ⟶ Spec (.of k[T;T⁻¹])) (q : Y ⟶ Spec (.of k)) (hq : q = f ≫ sB)
    (hP : IsPullback p1 p2 q (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
    {y' : Y'} {w : Y} (hw : p1.base y' = w) (c : ToroidalChartOverBase sB DB f D w) :
    ∃ c' : ToroidalChartOverBase sB DB (p1 ≫ f) (D.comap p1) y',
      c'.relativeLogDimension = c.relativeLogDimension + 1 := by
  subst hq hw
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : Etale (AffineSpace.homOfVector (n := ULift.{u} (Fin 1)) p1
    (fun _ => p2.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))) :=
    etale_homOfVector_of_isPullback (f ≫ sB) p1 p2 hP
  have hcond := pullback.condition (f := c.φ) (g := p1)
  set g₀ : pullback c.φ p1 ⟶ 𝔸(ULift.{u} (Fin 1); c.U) :=
    AffineSpace.homOfVector (pullback.fst c.φ p1)
      (fun _ => (pullback.snd c.φ p1).appTop
        (p2.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))) with hg₀def
  have hg₀U : g₀ ≫ 𝔸(ULift.{u} (Fin 1); c.U) ↘ c.U = pullback.fst c.φ p1 :=
    AffineSpace.homOfVector_over _ _
  haveI : Etale g₀ := etale_pullback_homOfVector c.φ p1
    (p2.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))
  obtain ⟨e, he, hov, hel, her⟩ := Helpers_lem_tzn1_strict_smooth_chart.etaleAffineSpacePullback
    c.m 1 _ c.ψ rfl g₀
  rw [← Category.assoc g₀, hg₀U] at hov
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB (p1 ≫ f) (D.comap p1) y' c.V c.r c.u
    c.isBaseChart c.Q _ _ c.θ c.injective_gp c.not_isAddUnit (c.m + 1) (pullback c.φ p1)
    (pullback.snd c.φ p1) inferInstance ?_ ?_ e he ?_ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := c.mem_range
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.φ) (g := p1) x y' hx
    exact ⟨z, hz⟩
  · rintro _ ⟨z, rfl⟩
    have : (pullback.snd c.φ p1 ≫ p1 ≫ f) = pullback.fst c.φ p1 ≫ c.φ ≫ f := by
      rw [← Category.assoc, ← hcond, Category.assoc]
    rw [this]
    exact c.range_subset ⟨(pullback.fst c.φ p1).base z, by simp [Scheme.Hom.comp_apply]⟩
  · rw [← Category.assoc e, hov]
    simp only [Category.assoc]
    rw [c.pr_comp_ψ, ← Category.assoc, hcond, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp D (pullback.snd c.φ p1) p1, ← hcond,
      Scheme.IdealSheafData.comap_comp D (pullback.fst c.φ p1) c.φ, c.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp]
    simp only [← Category.assoc, hov]
  · have := r_le_finrank c
    show c.m + 1 + Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) - c.r =
      c.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) - c.r + 1
    omega

/-- Off the centre, where the blow-up is the product with `𝔾ₘ`, a chart of `W` induces a chart of
the blow-up with the relative logarithmic dimension raised by one. -/
private theorem exists_chart_blowup_off {W W' : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)} (Wo : W.Opens)
    (e : (σ ⁻¹ᵁ Wo).toScheme ≅ pullback (Wo.ι ≫ f ≫ sB)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
    (he1 : e.hom ≫ pullback.fst _ _ = σ ∣_ Wo)
    (hb : ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
      (σ ⁻¹ᵁ Wo).ι = (DW.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ)).radical)
    (w' : W') (hwo : σ.base w' ∈ Wo)
    (c : ToroidalChartOverBase sB DB f DW (σ.base w')) :
    ∃ c' : ToroidalChartOverBase sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w',
      c'.relativeLogDimension = c.relativeLogDimension + 1 := by
  have hwo' : w' ∈ σ ⁻¹ᵁ Wo := hwo
  set y'' : (σ ⁻¹ᵁ Wo).toScheme := ⟨w', hwo'⟩ with hy''
  have hres : (σ ⁻¹ᵁ Wo).ι ≫ σ = σ ∣_ Wo ≫ Wo.ι := (morphismRestrict_ι σ Wo).symm
  have hpt : Wo.ι.base ((σ ∣_ Wo).base y'') = σ.base w' :=
    (congrArg (fun g : (σ ⁻¹ᵁ Wo).toScheme ⟶ W => g.base y'') hres).symm
  obtain ⟨c₁, hc₁⟩ := exists_chart_of_pullback_etale (sB := sB) (DB := DB) (f := f) (D := DW)
    Wo.ι (f' := Wo.ι ≫ f) rfl (y' := (σ ∣_ Wo).base y'') (w := σ.base w') hpt c
  have hP : IsPullback (σ ∣_ Wo) (e.hom ≫ pullback.snd _ _) ((Wo.ι ≫ f) ≫ sB)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
    rw [Category.assoc]
    refine IsPullback.of_iso_pullback ⟨?_⟩ e he1 rfl
    rw [← he1, Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨c₂, hc₂⟩ := exists_chart_prod (sB := sB) (DB := DB) (σ ∣_ Wo) (e.hom ≫ pullback.snd _ _)
    ((Wo.ι ≫ f) ≫ sB) rfl hP (y' := y'') rfl c₁
  obtain ⟨c₃, hc₃⟩ := exists_chart_radical c₂
  obtain ⟨c₄, hc₄⟩ := exists_chart_of_comp_etale (sB := sB) (DB := DB) (σ ⁻¹ᵁ Wo).ι
    (f := σ ≫ f)
    (D := (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (f' := σ ∣_ Wo ≫ Wo.ι ≫ f) (by rw [← Category.assoc, hres, Category.assoc])
    (D' := ((DW.comap Wo.ι).comap (σ ∣_ Wo)).radical)
    (by rw [hb, hres, Scheme.IdealSheafData.comap_comp DW (σ ∣_ Wo) Wo.ι])
    (y' := y'') (w := w') rfl c₃
  exact ⟨c₄, by rw [hc₄, hc₃, hc₂, hc₁]⟩

/-- **A cobordant blow-up raises the relative logarithmic dimension by at most one.** At every
point `w'` of the blow-up there are toroidal charts of `W` at `σ w'` and of `W'` at `w'` whose
relative logarithmic dimensions differ by at most one. -/
private theorem exists_chart_blowup {W W' : Scheme.{u}} {f : W ⟶ B} {DW K : W.IdealSheafData}
    {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hW : IsLogSmoothOver sB DB f DW)
    (hK : IsToroidalCentre sB DB f DW K d) (w' : W') :
    ∃ (c : ToroidalChartOverBase sB DB f DW (σ.base w'))
      (c'' : ToroidalChartOverBase sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w'),
      c''.relativeLogDimension ≤ c.relativeLogDimension + 1 := by
  have hd := hK.pos
  by_cases hw : σ.base w' ∈ K.support
  · obtain ⟨c, n, -, r, q, -, hJ⟩ := hK.exists_adapted _ hw
    obtain ⟨ι₀, hι₀, μ, ψ', -, -, -, -, -, hbase, hinj, hnu, hetφ, hsub, hsubV, hetψ, hpr,
      hcomap, -, -, -⟩ := hσ.exists_toroidalChart hd c n q hJ
    haveI := (isToricAddMonoid_modelMonoid c.Q q d).1
    have hmem : w' ∈ σ.base ⁻¹' Set.range c.φ.base := c.mem_range
    refine ⟨c, @ToroidalChartOverBase.mk _ _ _ _ sB DB (σ ≫ f) _ w' c.V c.r c.u
      (hbase w' hmem) (modelMonoid c.Q q d) _ _ (ι₀.comp c.θ) hinj hnu c.m
      (pullback σ c.φ) (pullback.fst σ c.φ) hetφ (hsub hmem) hsubV ψ' hetψ hpr hcomap, ?_⟩
    obtain ⟨hfin, hfree⟩ := free_finite_grothendieck c.Q
    haveI := hfin
    haveI := hfree
    have hbij := (isToricAddMonoid_modelMonoid c.Q q d).2.1
    let L := LinearEquiv.ofBijective
      (Algebra.GrothendieckAddGroup.lift (modelMonoid c.Q q d).subtype).toIntLinearMap hbij
    have hrk : Module.finrank ℤ (Algebra.GrothendieckAddGroup (modelMonoid c.Q q d)) =
        Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) + 1 := by
      rw [L.finrank_eq, Module.finrank_prod, Module.finrank_self]
    show c.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup (modelMonoid c.Q q d)) - c.r ≤
      c.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) - c.r + 1
    omega
  · obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase (σ.base w')
    obtain ⟨e, he1, -, -, hb⟩ := hσ.exists_iso_pullback_off_support hd DW
    obtain ⟨c₄, hc₄⟩ := exists_chart_blowup_off (K.support.compl) e he1 hb w' hw c
    exact ⟨c, c₄, hc₄.le⟩

/-- The torus `𝔾ₘ` factor of the tori `T_i` of a cobordant sequence. -/
private noncomputable abbrev torusG (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The torus `T_i = 𝔾ₘ^i` of a cobordant sequence of length `i`. -/
private noncomputable abbrev torus (k : Type u) [Field k] (i : ℕ) : Over (Spec (.of k)) :=
  (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X

/-- Every toroidal chart of a scheme `Z` over `B` at `x` gives a toroidal chart of `T × Z` at every
point over `x`, for the pulled back boundary, with the relative logarithmic dimension raised by
`j`. -/
private def TorusChartProp (T : Over (Spec (.of k))) (j : ℕ) : Prop :=
  ∀ (Z : Over (Spec (.of k))) (fZ : Z.left ⟶ B) (_ : Z.hom = fZ ≫ sB) (D : Z.left.IdealSheafData)
    (x : Z.left) (c : ToroidalChartOverBase sB DB fZ D x) (u : (T ⊗ Z).left)
    (_ : (snd T Z).left.base u = x),
    ∃ c' : ToroidalChartOverBase sB DB ((snd T Z).left ≫ fZ) (D.comap (snd T Z).left) u,
      c'.relativeLogDimension = c.relativeLogDimension + j

private theorem assoc_inv_snd {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y Z : C) :
    (α_ X Y Z).inv ≫ snd (X ⊗ Y) Z = snd X (Y ⊗ Z) ≫ snd Y Z := by simp

private theorem assoc_hom_snd_snd {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X Y Z : C) : (α_ X Y Z).hom ≫ snd X (Y ⊗ Z) ≫ snd Y Z = snd (X ⊗ Y) Z := by simp

private theorem torusChartProp_unit :
    TorusChartProp (sB := sB) (DB := DB) (𝟙_ (Over (Spec (.of k)))) 0 := by
  intro Z fZ hZ D x c u hu
  haveI : IsIso (snd (𝟙_ (Over (Spec (.of k)))) Z) := by
    rw [← leftUnitor_hom]; infer_instance
  haveI : IsIso (snd (𝟙_ (Over (Spec (.of k)))) Z).left := inferInstance
  obtain ⟨c', hc'⟩ := exists_chart_of_pullback_etale (sB := sB) (DB := DB)
    (snd (𝟙_ (Over (Spec (.of k)))) Z).left (f := fZ) (D := D) (f' := _) rfl hu c
  exact ⟨c', by simpa using hc'⟩

private theorem torusChartProp_tensor {T : Over (Spec (.of k))} {j : ℕ}
    (h : TorusChartProp (sB := sB) (DB := DB) T j) :
    TorusChartProp (sB := sB) (DB := DB) (T ⊗ torusG k) (j + 1) := by
  intro Z fZ hZ D x c u hu
  have hZ₁ : (torusG k ⊗ Z).hom = ((snd (torusG k) Z).left ≫ fZ) ≫ sB := by
    rw [Category.assoc, ← hZ, Over.w (snd (torusG k) Z)]
  obtain ⟨u'', hu''⟩ : ∃ u'', u'' = (α_ T (torusG k) Z).hom.left.base u := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = (snd T (torusG k ⊗ Z)).left.base u'' := ⟨_, rfl⟩
  have hx₁x : (snd (torusG k) Z).left.base x₁ = x := by
    rw [hx₁, hu'', ← hu]
    exact congrArg (fun g : (T ⊗ torusG k) ⊗ Z ⟶ Z => g.left.base u)
      (assoc_hom_snd_snd T (torusG k) Z)
  obtain ⟨c₁, hc₁⟩ := exists_chart_prod (sB := sB) (DB := DB) (snd (torusG k) Z).left
    (fst (torusG k) Z).left Z.hom hZ
    (IsPullback.of_hasPullback (torusG k).hom Z.hom).flip (y' := x₁) hx₁x c
  obtain ⟨c₂, hc₂⟩ := h (torusG k ⊗ Z) ((snd (torusG k) Z).left ≫ fZ) hZ₁
    (D.comap (snd (torusG k) Z).left) x₁ c₁ u'' hx₁.symm
  have hρ : (α_ T (torusG k) Z).inv.left ≫ (snd (T ⊗ torusG k) Z).left =
      (snd T (torusG k ⊗ Z)).left ≫ (snd (torusG k) Z).left :=
    congrArg (fun g => g.left) (assoc_inv_snd T (torusG k) Z)
  haveI : IsIso (α_ T (torusG k) Z).inv.left := inferInstance
  have hρb : (α_ T (torusG k) Z).inv.left.base u'' = u := by
    rw [hu'']
    exact congrArg (fun g : (T ⊗ torusG k) ⊗ Z ⟶ (T ⊗ torusG k) ⊗ Z => g.left.base u)
      (α_ T (torusG k) Z).hom_inv_id
  obtain ⟨c₃, hc₃⟩ := exists_chart_of_comp_etale (sB := sB) (DB := DB)
    (α_ T (torusG k) Z).inv.left
    (f := (snd (T ⊗ torusG k) Z).left ≫ fZ) (D := D.comap (snd (T ⊗ torusG k) Z).left)
    (f' := (snd T (torusG k ⊗ Z)).left ≫ (snd (torusG k) Z).left ≫ fZ)
    (by rw [← Category.assoc, hρ, Category.assoc])
    (D' := (D.comap (snd (torusG k) Z).left).comap (snd T (torusG k ⊗ Z)).left)
    (by rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hρ])
    hρb c₂
  exact ⟨c₃, by rw [hc₃, hc₂, hc₁]; omega⟩

private theorem torusChartProp_torus (i : ℕ) :
    TorusChartProp (sB := sB) (DB := DB) (torus k i) i := by
  induction i with
  | zero => exact torusChartProp_unit
  | succ i ih => exact torusChartProp_tensor ih

private theorem exists_point_over (i : ℕ) (Z : Over (Spec (.of k))) (z : Z.left) :
    ∃ u : (torus k i ⊗ Z).left, (snd (torus k i) Z).left.base u = z := by
  let s : Z ⟶ torus k i ⊗ Z := lift (toUnit Z ≫ MonObj.one) (𝟙 Z)
  refine ⟨s.left.base z, ?_⟩
  have : s ≫ snd _ _ = 𝟙 Z := by simp [s]
  exact congrArg (fun g : Z ⟶ Z => g.left.base z) this

/-- Along a cobordant sequence, the stages are log smooth and the toroidal charts of the `i`-th
stage have relative logarithmic dimension at most `n + i`. -/
private theorem cobordantSequence_bound [CharZero k] {W : Scheme.{u}} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℤ}
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k i) (Over.mk (fX ≫ sB))} {s : Fin i → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW i X fX DX act s) :
    IsLogSmoothOver sB DB fX DX ∧
      ∀ (w : X) (c : ToroidalChartOverBase sB DB fX DX w),
        (c.relativeLogDimension : ℤ) ≤ n + i := by
  induction S with
  | nil hW => exact ⟨hW, fun w c => by simpa using hdim w c⟩
  | @snoc m X fX DX act s₀ S K d hK cK cW X' σ s act' hcb hsc hss hX' hact' ih =>
    refine ⟨hX', fun w' c' => ?_⟩
    obtain ⟨inst, -, hσ⟩ := hcb
    obtain ⟨c, c'', hle⟩ := exists_chart_blowup hσ ih.1 hK w'
    have h1 := relativeLogDimension_eq_of_isLogSmoothOver hX' c' c''
    have h2 := ih.2 (σ.base w') c
    push_cast
    omega

end SliceDim

/-- **Slices have the original dimension.** Let `(W, D_W, f)` be a log smooth `B`-scheme all of
whose toroidal charts have relative logarithmic dimension `≤ n`, let `S` be a cobordant sequence
of length `i` on `W` ending at `(X, D_X, f_X)` with its action of `T_i = 𝔾ₘ^i`, and let
`ρ : T_i × S' → X` be a slice chart. Then every toroidal chart of the slice `S'` has relative
logarithmic dimension `≤ n`. -/
@[mmp "lem_tzn1_al_slices_dimension"]
public theorem CobordantSequence.relativeLogDimension_le_of_sliceChart {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s) {n : ℤ}
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB fX act DX)
    (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x) :
    (c.relativeLogDimension : ℤ) ≤ n := by
  obtain ⟨-, hX⟩ := cobordantSequence_bound hdim S
  obtain ⟨u, hu⟩ := exists_point_over (k := k) i (Over.mk (ρ.fS ≫ sB)) x
  obtain ⟨c₁, hc₁⟩ := torusChartProp_torus (sB := sB) (DB := DB) i (Over.mk (ρ.fS ≫ sB))
    ρ.fS rfl ρ.DS x c u hu
  haveI := ρ.etale
  obtain ⟨c₂, hc₂⟩ := exists_chart_of_comp_etale (sB := sB) (DB := DB) ρ.ρ.left
    (f := fX) (D := DX) ρ.comp_eq ρ.comap_eq (y' := u) (w := ρ.ρ.left.base u) rfl c₁
  have := hX _ c₂
  omega

end MMP

end
