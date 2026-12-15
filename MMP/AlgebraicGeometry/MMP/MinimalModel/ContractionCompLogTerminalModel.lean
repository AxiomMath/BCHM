module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp

/-!
# Composing a birational contraction with a log terminal model

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `(X, Δ)` a dlt
pair and `φ : X ⤏ Y` a birational contraction over `U` onto a normal quasi-projective variety
`Y`, projective over `U`, such that `(Y, Γ)` is dlt for `Γ = φ_* Δ` and
`a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F` of `X`. If
`ψ : Y ⤏ Z` is a log terminal model of `K_Y + Γ` over `U`, then `ψ ∘ φ` is a log terminal model
of `K_X + Δ` over `U`.

The log discrepancy of a `φ`-exceptional divisor increases strictly along `φ` by hypothesis and
does not decrease along the `(K_Y + Γ)`-negative map `ψ`; a divisor of `X` that is not
`φ`-exceptional but is contracted by `ψ ∘ φ` has a `ψ`-exceptional image, whose log discrepancy
increases strictly along `ψ`. The negativity criterion by log discrepancies then shows that
`ψ ∘ φ` is `(K_X + Δ)`-negative.

## Main results

* `IsLogTerminalModel.comp_of_isLogDiscrepancy_lt`: `ψ ∘ φ` is a log terminal model of
  `K_X + Δ` over `U`.

## Implementation notes

The varieties are over `ℂ`, as in [BCHM]. The composite `ψ ∘ φ` is Mathlib's
`AlgebraicGeometry.Scheme.RationalMap.comp φ ψ`, defined for a dominant `φ`; dominance of `φ`
is an instance argument (it follows from birationality).

The canonical divisor `K_X` of `X` is fixed, with `K_X + Δ` `ℝ`-Cartier, and `K_Y = φ_* K_X`,
so that `ψ` is a log terminal model of `φ_*(K_X + Δ) = K_Y + Γ`. All structure morphisms to
`U` are compatible with those to `Spec ℂ`, through a structure morphism `U ⟶ Spec ℂ`.

The function fields are identified by a ring map `θ : ℂ(Y) → ℂ(X)` such that `Spec θ`, followed
by the generic point of `Y`, is the restriction of `φ` to the generic point of `X`; the divisor
`ord_F` of `ℂ(X)` is then the divisor `ord_F ∘ θ` of `ℂ(Y)`. The log discrepancy
`IsLogDiscrepancy` is a predicate on its value, and the inequality is asked of every pair of
values; the values exist and are unique, so this is the inequality of [BCHM].

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsLogTerminalModel

open MMP.Mori MMP.Flips

section Helpers

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_xy {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- If a birational morphism `f : X ⟶ Y` onto a normal scheme maps the generic point of a prime
divisor `E` to that of a prime divisor `Q`, then `ord_E`, read in `k(Y)`, is `ord_Q`. -/
private theorem valuationOver_eq_divisorialValuation_xy {X Y : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} (hf : IsBirationalMorphism f) [IsDominant f] (E : Mori.PrimeDivisor X)
    (Q : Mori.PrimeDivisor Y) (heq : f E.genericPoint = Q.genericPoint) :
    E.valuationOver f = Q.divisorialValuation := by
  have := Q.isDiscreteValuationRing_localRing
  have : ValuationRing (Y.presheaf.stalk (f E.genericPoint)) := by rw [heq]; infer_instance
  have := MMP.Positivity.isIso_stalkMap_of_valuationRing f hf.functionFieldMap_bijective
    E.genericPoint
  refine Valuation.ext fun t => ?_
  rw [Mori.PrimeDivisor.valuationOver_apply]
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero, map_zero]
  rw [Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).mpr ht),
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ht,
    MMP.Positivity.ord_functionFieldMap_of_isIso f E Q heq t]

/-- `ord_G` read in `k(Y)` through `q` is `ord_G` read in `k(X)` through `p`, followed by the
identification `θ : k(Y) → k(X)` induced by `φ = q ∘ p⁻¹`. -/
private theorem valuationOver_snd_eq_comap_xy {W X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] {φ : X.RationalMap Y} {p : W ⟶ X}
    {q : W ⟶ Y} [IsDominant p] [IsDominant q] {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) (G : Mori.PrimeDivisor W) :
    G.valuationOver q = (G.valuationOver p).comap θ := by
  refine Valuation.ext fun t => ?_
  rw [Mori.PrimeDivisor.valuationOver_apply, Valuation.comap_apply,
    Mori.PrimeDivisor.valuationOver_apply,
    Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h hinv hcomp θ
      hθ t]

/-- **Existence of the log discrepancy of a strict transform on the target.** Let `(W, p, q)` be a
common resolution of a birational contraction `φ : X ⤏ Y` of normal varieties, `G` a prime divisor
of `W` with `p_* G = F`, and `K_Y + Γ` an `ℝ`-Cartier combination with `K_Y` canonical. Then
`ord_F ∘ θ` has a log discrepancy with respect to `(Y, Γ)`. -/
private theorem exists_isLogDiscrepancy_xy {X Y W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {φ : X.RationalMap Y}
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {KY : Divisor Y} {Γ : RDivisor Y} (hKY : KY.IsCanonicalDivisor sY n)
    (hKΓ : IsCartierCombination (Divisor.toRDivisor KY + Γ))
    (G : Mori.PrimeDivisor W) (F : Mori.PrimeDivisor X)
    (hGF : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some F) :
    ∃ b' : ℝ, IsLogDiscrepancy sY n KY Γ (F.divisorialValuation.comap θ) b' := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : X.IsSeparated := hX.isSeparated
  have hGp : p G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G F).1 hGF
  have hv1 : G.valuationOver p = F.divisorialValuation :=
    valuationOver_eq_divisorialValuation_xy hpq.isBirationalMorphism_fst G F hGp
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv2 : G.valuationOver q = F.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_xy hinv hcomp θ hθ G
  let EY : ProperDivisorOver ℂ sY :=
    ⟨⟨W, q, hWq, hpq.isBirationalMorphism_snd, G⟩, inferInstance⟩
  obtain ⟨b', hb'⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
      hY hKY hKΓ EY
  exact ⟨b', by rw [← hv2]; exact hb'⟩

private theorem isDominant_of_isInverse_left_xy {X' Y' : Scheme.{0}} {f : X'.RationalMap Y'}
    {h : Y'.RationalMap X'} (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

private theorem comp_eq_id_of_isInverse_xy {X' Y' : Scheme.{0}} [IsIntegral X'] [Nonempty Y']
    {f : X'.RationalMap Y'} {h : Y'.RationalMap X'} [f.IsDominant]
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X' := by
  obtain ⟨e, rfl, rfl⟩ := H
  exact e.toRationalMap_comp_symm_toRationalMap

/-- A representative of a birational map, defined at the generic point of a prime divisor, does
not send it to a point of coheight zero. -/
private theorem coheight_image_ne_zero_xy {X' Y' : Scheme.{0}} [IsIntegral X'] [IsIntegral Y']
    [X'.IsSeparated] {φ : X'.RationalMap Y'} (hφ : Mori.RationalMap.IsBirational φ)
    (g : X'.PartialMap Y') (hg : g.toRationalMap = φ) (P : Mori.PrimeDivisor X')
    (hP : P.genericPoint ∈ g.domain) :
    Order.coheight (g.hom ⟨P.genericPoint, hP⟩) ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := hφ
  have hinv : Mori.RationalMap.IsInverse φ e.symm.toRationalMap := ⟨e, he, rfl⟩
  haveI := isDominant_of_isInverse_left_xy hinv
  haveI : IsDominant g.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff g).mp (hg ▸ inferInstance)
  have hcomp := comp_eq_id_of_isInverse_xy hinv
  subst hg
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hyη : y = genericPoint Y' := by
    have h1 : genericPoint Y' ⤳ y := genericPoint_specializes y
    have h2 : y ⤳ genericPoint Y' := Scheme.le_iff_specializes.mp
      ((Order.coheight_eq_zero.mp h0) (Scheme.le_iff_specializes.mpr h1))
    exact (h2.antisymm h1).eq
  have hηt : genericPoint Y' ∈ e.target :=
    (genericPoint_specializes _).mem_open e.target.2 e.dense_target.nonempty.choose_spec
  have hyt : y ∈ e.target := hyη ▸ hηt
  obtain ⟨hd, hval⟩ := g.exists_comp_hom_apply e.symm.toPartialMap P.genericPoint hP hyt
  have hc : (g.comp e.symm.toPartialMap).toRationalMap =
      (Scheme.PartialMap.id X').toRationalMap :=
    (Scheme.RationalMap.toRationalMap_comp g e.symm.toPartialMap).symm.trans hcomp
  have hid := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq hc hd
    (show P.genericPoint ∈ (Scheme.PartialMap.id X').domain from trivial)
  have hid' : (Scheme.PartialMap.id X').hom ⟨P.genericPoint, trivial⟩ = P.genericPoint := rfl
  rw [hval, hid'] at hid
  have h1 : Order.coheight (e.symm.toPartialMap.hom ⟨y, hyt⟩) = 0 := by
    let z : e.target.toScheme := ⟨y, hyt⟩
    change Order.coheight (e.source.ι (e.iso.inv z)) = 0
    rw [Topology.IsOpenEmbedding.coheight_eq _ e.source.ι.isOpenEmbedding,
      Topology.IsOpenEmbedding.coheight_eq _ e.iso.inv.isOpenEmbedding]
    have := Topology.IsOpenEmbedding.coheight_eq (x := z) _ e.target.ι.isOpenEmbedding
    rw [← h0]
    exact this.symm
  rw [hid, P.coheight_genericPoint] at h1
  exact absurd h1 (by norm_num)

/-- A non-exceptional prime divisor of a birational map between separated integral schemes has a
transform. -/
private theorem exists_transformPrimeDivisor_eq_some_xy {X' Y' : Scheme.{0}} [IsIntegral X']
    [IsIntegral Y'] [X'.IsSeparated] [Y'.IsSeparated] {φ : X'.RationalMap Y'}
    (hφ : Mori.RationalMap.IsBirational φ) {P : Mori.PrimeDivisor X'}
    (h : ¬ Mori.RationalMap.IsExceptional φ P) :
    ∃ Q, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  obtain ⟨hdef, hlt⟩ := not_imp.mp (mt Mori.RationalMap.isExceptional_iff.mpr h)
  obtain ⟨g, hP, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have htr := MMP.Flips.coe_transform_eq_closure_singleton g hg P hP
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hle : Order.coheight y ≤ 1 := by
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at hlt
    push Not at hlt
    obtain ⟨x, hx, hx2⟩ := hlt
    rw [htr] at hx
    have hxy : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
    have h3 := Order.coheight_anti hxy
    have h4 : Order.coheight x ≤ 1 := by
      generalize Order.coheight x = t at hx2 ⊢
      induction t using ENat.recTopCoe with
      | top => exact absurd hx2 (by simp)
      | coe n =>
        have h6 : n < 2 := by exact_mod_cast hx2
        have h7 : n ≤ 1 := by omega
        exact_mod_cast h7
    exact h3.trans h4
  have hne := coheight_image_ne_zero_xy hφ g hg P hP
  have h1 : Order.coheight y = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1,
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hP
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1)⟩

/-- A prime divisor with a transform is not exceptional. -/
private theorem not_isExceptional_of_transformPrimeDivisor_eq_some_xy {X' Y' : Scheme.{0}}
    {φ : X'.RationalMap Y'} {P : Mori.PrimeDivisor X'} {E : Mori.PrimeDivisor Y'}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E) :
    ¬ Mori.RationalMap.IsExceptional φ P := by
  rw [Mori.RationalMap.isExceptional_iff]
  intro H
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h
  have h2 := H hdef
  have hsupp := Mori.RationalMap.support_transformPrimeDivisor h
  have h3 : closedsCodimension (Mori.RationalMap.transform φ P.idealSheaf.support) = 1 := by
    have : Mori.RationalMap.transform φ P.idealSheaf.support =
        ⟨_, (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint).isClosed⟩ := by
      ext1
      rw [← hsupp, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      rfl
    rw [this, closedsCodimension_coe]
    exact E.codimension_closure_genericPoint
  rw [h3] at h2
  norm_num at h2

/-- A `D`-negative birational contraction is `D`-non-positive. -/
private theorem isNonPositive_of_isNegative_xy {k : Type} [Field k] {X Y U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {D : RDivisor X} (h : RationalMap.IsNegative sX sY π πY φ D) :
    RationalMap.IsNonPositive sX sY π πY φ D := by
  obtain ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4, -⟩ := h.exists_commonResolution
  exact ⟨h.isBirationalContractionOver, W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4⟩

/-- If `φ_* F = Q` and `ψ_* Q = R` for prime divisors, then `(ψ ∘ φ)_* F = R`. -/
private theorem transformPrimeDivisor_comp_eq_some_xy {k : Type} [Field k]
    {X Y Z U : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U}
    {φ : X.RationalMap Y} [φ.IsDominant] {ψ : Y.RationalMap Z}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY) (hZ : IsNormalVariety k sZ)
    (hφ : IsBirationalContractionOver π πY φ) (hψ : IsBirationalContractionOver πY πZ ψ)
    {F : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y} {R : Mori.PrimeDivisor Z}
    (hFQ : Mori.RationalMap.transformPrimeDivisor φ F = some Q)
    (hQR : Mori.RationalMap.transformPrimeDivisor ψ Q = some R) :
    Mori.RationalMap.transformPrimeDivisor (φ.comp ψ) F = some R := by
  have h := IsBirationalContractionOver.transformDivisor_comp hX hY hZ hφ hψ
    (Finsupp.single F (1 : ℤ))
  rw [Mori.RationalMap.transformDivisor_single_of_eq_some hFQ,
    Mori.RationalMap.transformDivisor_single_of_eq_some hQR] at h
  rcases hη : Mori.RationalMap.transformPrimeDivisor (φ.comp ψ) F with _ | R'
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hη] at h
    exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hη] at h
    exact congrArg some (Finsupp.single_left_injective one_ne_zero h)

end Helpers

/-- **Composing with a log terminal model** (BCHM 3.6.10). Let `π : X ⟶ U` be projective, with
`X` and `U` quasi-projective over `ℂ`, `(X, Δ)` a dlt pair with canonical divisor `K_X`, and
`φ : X ⤏ Y` a birational contraction over `U` onto a normal quasi-projective variety `Y` such
that `(Y, φ_* Δ)` is dlt and `a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, φ_* Δ)` for every `φ`-exceptional
prime divisor `F` of `X`. If `ψ : Y ⤏ Z` is a log terminal model of `K_Y + φ_* Δ` over `U`,
with `K_Y = φ_* K_X`, then `ψ ∘ φ` is a log terminal model of `K_X + Δ` over `U`. -/
@[mmp "lem_bcv_model_xy"]
public theorem comp_of_isLogDiscrepancy_lt
    {X Y Z U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian Z] [IsNormal Z]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} {πZ : Z ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    (hπZs : πZ ≫ sU = sZ)
    {φ : X.RationalMap Y} [φ.IsDominant] (hφ : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hΓ : IsDivisoriallyLogTerminal sY (Mori.RationalMap.transformDivisor φ Δ))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (hlt : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
      ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
        IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' →
        b < b')
    {ψ : Y.RationalMap Z}
    (hψ : IsLogTerminalModel sY sZ πY πZ n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) ψ) :
    IsLogTerminalModel sX sZ π πZ n K Δ (φ.comp ψ) := by
  classical
  have hX : IsNormalVariety ℂ sX := hΔ.isNormalVariety
  have hY : IsNormalVariety ℂ sY := hΓ.isNormalVariety
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZ : IsNormalVariety ℂ sZ := ⟨((isQuasiProjectiveVariety_iff ℂ sZ).1 hZq).1, inferInstance⟩
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZ.1.toLocallyOfFiniteType
  haveI : CompactSpace Z := by
    haveI := hZ.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sZ
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : X.IsSeparated := hX.isSeparated
  haveI : Y.IsSeparated := hY.isSeparated
  haveI : Z.IsSeparated := hZ.isSeparated
  obtain ⟨-, hKY, hKΓ, -⟩ := hψ.isLogCanonical
  have hψbc : IsBirationalContractionOver πY πZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hψnp := isNonPositive_of_isNegative_xy hψ.isNegative
  have hcompK : Mori.RationalMap.transformDivisor (φ.comp ψ) K =
      Mori.RationalMap.transformDivisor ψ (Mori.RationalMap.transformDivisor φ K) :=
    IsBirationalContractionOver.transformDivisor_comp hX hY hZ hφ hψbc K
  have hcompΔ : Mori.RationalMap.transformDivisor (φ.comp ψ) Δ =
      Mori.RationalMap.transformDivisor ψ (Mori.RationalMap.transformDivisor φ Δ) :=
    IsBirationalContractionOver.transformDivisor_comp hX hY hZ hφ hψbc Δ
  have hcompKΔ : Mori.RationalMap.transformDivisor (φ.comp ψ) (Divisor.toRDivisor K + Δ) =
      Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor φ K) + Mori.RationalMap.transformDivisor φ Δ) := by
    rw [IsBirationalContractionOver.transformDivisor_comp hX hY hZ hφ hψbc, map_add,
      transformDivisor_toRDivisor_xy]
  obtain ⟨θ', hθ'⟩ := hψbc.isBirational.exists_functionField_ringHom
  have hθ₂ : Spec.map (CommRingCat.ofHom (θ.comp θ')) ≫ Z.fromSpecStalk (genericPoint Z) =
      (φ.comp ψ).fromFunctionField := by
    rw [Scheme.RationalMap.fromFunctionField_comp φ ψ _ hθ, ← hθ', CommRingCat.ofHom_comp,
      Spec.map_comp, Category.assoc]
  have hψnef : IsRelativelyNef ℂ sZ πZ (Mori.RationalMap.transformDivisor ψ
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ)) := hψ.isRelativelyNef
  have hnef : IsRelativelyNef ℂ sZ πZ
      (Mori.RationalMap.transformDivisor (φ.comp ψ) (Divisor.toRDivisor K + Δ)) := by
    rwa [hcompKΔ]
  have key : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional (φ.comp ψ) F →
      ∀ b b₂ : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
        IsLogDiscrepancy sZ n (Mori.RationalMap.transformDivisor (φ.comp ψ) K)
          (Mori.RationalMap.transformDivisor (φ.comp ψ) Δ)
          (F.divisorialValuation.comap (θ.comp θ')) b₂ → b < b₂ := by
    intro F hF b b₂ hb hb₂
    have hb₂' : IsLogDiscrepancy sZ n
        (Mori.RationalMap.transformDivisor ψ (Mori.RationalMap.transformDivisor φ K))
        (Mori.RationalMap.transformDivisor ψ (Mori.RationalMap.transformDivisor φ Δ))
        ((F.divisorialValuation.comap θ).comap θ') b₂ := by
      rwa [hcompK, hcompΔ] at hb₂
    by_cases hexc : Mori.RationalMap.IsExceptional φ F
    · obtain ⟨W, p, q, hpq, -, hLN, hN, hC, -⟩ :=
        MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg
          sU hX hY hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
          hφ.isBirational hφ.isOver
      haveI := hLN
      haveI := hN
      haveI := hC
      have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
      haveI : IsIntegral W := hWp.1.toIsIntegral
      haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
      obtain ⟨G, hG, -⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hX hWp.1
        hpq.isBirationalMorphism_fst F
      obtain ⟨b₁, hb₁⟩ := exists_isLogDiscrepancy_xy hX hY hpq θ hθ hKY hKΓ G F hG
      have h1 := hlt F hexc b b₁ hb hb₁
      have h2 := hψnp.le_of_isLogDiscrepancy θ' hθ' hb₁ hb₂'
      linarith
    · obtain ⟨Q, hQ⟩ := exists_transformPrimeDivisor_eq_some_xy hφ.isBirational hexc
      have hQexc : Mori.RationalMap.IsExceptional ψ Q := by
        by_contra hQe
        obtain ⟨R, hR⟩ := exists_transformPrimeDivisor_eq_some_xy hψbc.isBirational hQe
        exact not_isExceptional_of_transformPrimeDivisor_eq_some_xy
          (transformPrimeDivisor_comp_eq_some_xy hX hY hZ hφ hψbc hQ hR) hF
      have hv : F.divisorialValuation.comap θ = Q.divisorialValuation :=
        MMP.Mori.RationalMap.IsBirational.divisorialValuation_comap_eq hφ.isBirational θ hθ hQ
      have hbQ := (IsBirationalContractionOver.isLogDiscrepancy_divisorialValuation_iff hφ hX hY
        hK hKΔ hKY hKΓ hQ b).mpr hb
      rw [hv] at hb₂'
      exact (IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt hYq hZ hZq hUq
        hπYs hπZs hψbc hKY hΓ.toIsLogPair hKΓ hψnef θ' hθ').mp hψ.isNegative Q hQexc b b₂ hbQ hb₂'
  refine ⟨hΔ.isLogCanonical hK hKΔ, hZq, hψ.isQFactorial_target, ?_, ?_, ?_⟩
  · exact (IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt hXq hZ hZq hUq
      hπs hπZs (hφ.comp hψbc hX) hK hΔ.toIsLogPair hKΔ hnef (θ.comp θ') hθ₂).mpr key
  · rw [hcompΔ]; exact hψ.isDivisoriallyLogTerminal
  · exact hnef

end MMP.BCHM.RationalMap.IsLogTerminalModel
