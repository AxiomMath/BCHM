module
public import MMP.AlgebraicGeometry.Singularities.DivisorOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.DivisorLocalRingImage

/-!
# The valuation of a prime divisor and of its push-forward

Let `φ : X ⤏ Y` be a birational map of normal integral schemes and `P` a prime divisor of `X`
whose push-forward `φ_* P` is a prime divisor `Q` of `Y`. Then, under the identification of the
function fields `K(Y) ≅ K(X)` induced by `φ`, the divisorial valuations `ord_P` and `ord_Q`
coincide.

The map `φ` is defined at the generic point `η_P`, and a representative of `φ` sends `η_P` to a
point whose closure is `Q`, that is to `η_Q`. The local rings `𝒪_{X,P}` and `𝒪_{Y,Q}` are then
the same subring of the function field
(`Mori.RationalMap.IsBirational.map_range_algebraMap_localRing_eq`), and the two normalized
valuations with this discrete valuation ring are equal.

## Main results

* `Mori.RationalMap.IsBirational.divisorialValuation_comap_eq`: if `φ_* P = Q`, then
  `ord_P ∘ θ = ord_Q`, where `θ : K(Y) → K(X)` is the identification of function fields.

## Implementation notes

The identification `K(Y) ≅ K(X)` is a ring map `θ : K(Y) → K(X)` such that `Spec θ`, followed by
the generic point of `Y`, is the restriction of `φ` to the generic point of `X`. The divisor
`ord_P` of `K(X)` is `Mori.PrimeDivisor.divisorialValuation`, and as a divisor of `K(Y)` it is
`ord_P ∘ θ`.

The hypothesis `φ_* P = Q ≠ 0` is stated at the level of prime divisors as
`Mori.RationalMap.transformPrimeDivisor φ P = some Q`. This already contains that `φ` is defined
at the generic point of `P`, so no hypothesis that `φ` is a morphism in codimension one is
needed. Of the varieties, the statement uses that `X` and `Y` are integral, locally Noetherian and
normal (so that `ord_P` and `ord_Q` are discrete valuations), and that `Y` is separated (so that
all representatives of `φ` defined at `η_P` send it to the same point).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RationalMap.IsBirational

/-- Two partial maps to a separated scheme representing the same rational map agree at every
point of the intersection of their domains. -/
private theorem apply_eq_of_equiv {X Z : Scheme.{u}} [Z.IsSeparated] {g g' : X.PartialMap Z}
    (h : g.equiv g') {x : X} (hx : x ∈ g.domain) (hx' : x ∈ g'.domain) :
    g.hom ⟨x, hx⟩ = g'.hom ⟨x, hx'⟩ := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := h
  let D : X.Opens := g.domain ⊓ g'.domain
  have hWD : W ≤ D := le_inf hWl hWr
  let a : D.toScheme ⟶ Z := X.homOfLE (inf_le_left : D ≤ g.domain) ≫ g.hom
  let b : D.toScheme ⟶ Z := X.homOfLE (inf_le_right : D ≤ g'.domain) ≫ g'.hom
  have hk : X.homOfLE hWD ≫ a = X.homOfLE hWD ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
    exact hWe
  let l := Limits.equalizer.lift (f := a) (g := b) (X.homOfLE hWD) hk
  have hl : l ≫ Limits.equalizer.ι a b = X.homOfLE hWD := Limits.equalizer.lift_ι _ _
  have hclosed : IsClosed (Set.range (Limits.equalizer.ι a b)) :=
    (Scheme.Hom.isClosedEmbedding (Limits.equalizer.ι a b)).isClosed_range
  have hall : ∀ p : D.toScheme, p ∈ Set.range (Limits.equalizer.ι a b) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hopen : IsOpen (D.ι '' (Set.range (Limits.equalizer.ι a b))ᶜ) :=
      D.ι.isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
    obtain ⟨y, ⟨q, hq, hqy⟩, hyW⟩ := hW.inter_open_nonempty _ hopen ⟨D.ι p, p, hp, rfl⟩
    have : q ∈ Set.range (Limits.equalizer.ι a b) := by
      let w : W.toScheme := ⟨y, hyW⟩
      have hqe : q = X.homOfLE hWD w := by
        apply D.ι.isOpenEmbedding.injective
        rw [hqy]
        exact (Scheme.homOfLE_apply hWD w).symm
      rw [hqe, ← hl]
      exact ⟨l w, rfl⟩
    exact hq this
  obtain ⟨e, he⟩ := hall ⟨x, hx, hx'⟩
  have := congrArg (fun φ => φ e) (Limits.equalizer.condition a b)
  simp only [Scheme.Hom.comp_apply] at this
  rw [he] at this
  have e1 : X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩ = ⟨x, hx⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have e2 : X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩ = ⟨x, hx'⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  change g.hom (X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩) =
    g'.hom (X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩) at this
  rwa [e1, e2] at this

/-- If a representative `g'` of `φ` is defined at the generic point of a prime divisor `P`, the
transform of `P` under `φ` is the closure of the image of that generic point. -/
private theorem coe_transform_eq_closure_singleton' {X Y : Scheme.{u}} [Y.IsSeparated]
    {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hη : P.genericPoint ∈ (P.idealSheaf.support : Set X) := by
    change P.genericPoint ∈ P.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  refine le_antisymm ?_ ?_
  · have : Mori.RationalMap.transform φ P.idealSheaf.support ≤
        ⟨closure {g'.hom ⟨P.genericPoint, hP⟩}, isClosed_closure⟩ := by
      refine Mori.RationalMap.transform_le_iff.mpr fun g hg => ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq' : P.genericPoint ⤳ g.domain.ι q := by
        have : g.domain.ι q ∈ P.support := hq
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
        exact specializes_iff_mem_closure.mpr this
      have hηg : P.genericPoint ∈ g.domain := hq'.mem_open g.domain.isOpen q.2
      have h1 := (g.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
        (x := ⟨P.genericPoint, hηg⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
      have h2 := h1.map g.hom.continuous
      have h3 : g.hom ⟨P.genericPoint, hηg⟩ = g'.hom ⟨P.genericPoint, hP⟩ :=
        apply_eq_of_equiv (Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans hg'.symm)) hηg hP
      rw [h3] at h2
      exact specializes_iff_mem_closure.mp h2
    exact this
  · refine closure_minimal ?_ (Mori.RationalMap.transform φ P.idealSheaf.support).isClosed
    rw [Set.singleton_subset_iff]
    exact Mori.RationalMap.image_subset_transform g' hg' _ ⟨⟨P.genericPoint, hP⟩, hη, rfl⟩

/-- If the transform of a prime divisor `P` under `φ` is the prime divisor `E`, then the generic
point of `E` is the image of `η_P` under any representative of `φ` defined there. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some' {X Y : Scheme.{u}}
    [Y.IsSeparated] {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton' g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- Two prime divisors whose local rings correspond under an isomorphism of function fields have
corresponding divisorial valuations: both are normalized valuations of discrete valuation
rings, determined by their valuation rings. -/
private theorem divisorialValuation_comap_eq_of_equiv {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (P : Mori.PrimeDivisor X) (Q : Mori.PrimeDivisor Y) (t : X.functionField ≃+* Y.functionField)
    (H : ∀ a, t a ∈ (algebraMap Q.localRing Y.functionField).range ↔
      a ∈ (algebraMap P.localRing X.functionField).range) :
    Q.divisorialValuation.comap t.toRingHom = P.divisorialValuation := by
  have := P.isDiscreteValuationRing_localRing
  have := Q.isDiscreteValuationRing_localRing
  have hle : ∀ a, Q.divisorialValuation (t a) ≤ 1 ↔ P.divisorialValuation a ≤ 1 := fun a => by
    rw [Mori.PrimeDivisor.divisorialValuation_le_one_iff,
      Mori.PrimeDivisor.divisorialValuation_le_one_iff, H]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible Q.localRing
  have h1 : ∀ r : P.localRing,
      Q.divisorialValuation (t (algebraMap P.localRing X.functionField r)) ≤ 1 := fun r => by
    rw [hle, Mori.PrimeDivisor.divisorialValuation_le_one_iff]
    exact ⟨r, rfl⟩
  refine MMP.Positivity.DivisorOver.valuation_eq_of_isDiscreteValuationRing (R := P.localRing)
    h1 (fun r hr => ?_) ⟨t.symm (algebraMap Q.localRing Y.functionField ϖ'), ?_⟩
    (fun r => ?_) (fun r hr => ?_) ⟨_, P.divisorialValuation_algebraMap_of_irreducible hϖ⟩
  · change Q.divisorialValuation (t (algebraMap P.localRing X.functionField r)) < 1
    set x := algebraMap P.localRing X.functionField r
    by_contra hlt
    have heq : Q.divisorialValuation (t x) = 1 := le_antisymm (h1 r) (not_lt.1 hlt)
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at heq
      exact zero_ne_one heq
    have hinv : P.divisorialValuation x⁻¹ ≤ 1 := by
      rw [← hle, map_inv₀, map_inv₀, heq, inv_one]
    have hlt' : P.divisorialValuation x < 1 :=
      (Mori.PrimeDivisor.divisorialValuation_algebraMap_lt_one_iff _ r).2 hr
    have hne : P.divisorialValuation x ≠ 0 := (map_ne_zero _).2 hx0
    rw [map_inv₀] at hinv
    have := mul_lt_one_of_lt_of_le hlt' hinv
    rw [mul_inv_cancel₀ hne] at this
    exact lt_irrefl _ this
  · change Q.divisorialValuation (t (t.symm _)) = _
    rw [RingEquiv.apply_symm_apply, Q.divisorialValuation_algebraMap_of_irreducible hϖ']
  · rw [Mori.PrimeDivisor.divisorialValuation_le_one_iff]
    exact ⟨r, rfl⟩
  · exact (Mori.PrimeDivisor.divisorialValuation_algebraMap_lt_one_iff _ r).2 hr

/-- **The valuation of a prime divisor and of its push-forward.** Let `φ : X ⤏ Y` be a
birational map of normal integral locally Noetherian schemes with `Y` separated, and let
`θ : K(Y) → K(X)` be the identification of function fields induced by `φ`. If the push-forward
`φ_* P` of a prime divisor `P` of `X` is a prime divisor `Q` of `Y`, then `ord_P ∘ θ = ord_Q`. -/
@[mmp "lem_bcv_scaling_pushforward_valuation"]
public theorem divisorialValuation_comap_eq {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [Y.IsSeparated] {φ : X.RationalMap Y} (hφ : RationalMap.IsBirational φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hPQ : RationalMap.transformPrimeDivisor φ P = some Q) :
    P.divisorialValuation.comap θ = Q.divisorialValuation := by
  obtain ⟨hdef, -⟩ := RationalMap.transformPrimeDivisor_eq_some_iff.mp hPQ
  obtain ⟨g, hP, hg⟩ := RationalMap.definedAt_iff.mp hdef
  have hQ := genericPoint_eq_of_transformPrimeDivisor_eq_some' hPQ g hg hP
  have hrange := map_range_algebraMap_localRing_eq hφ θ hθ ⟨g, hg, hP, hQ.symm⟩
  have hθs : Function.Surjective θ := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P.localRing) x
    have ha : algebraMap P.localRing X.functionField a ∈
        (algebraMap Q.localRing Y.functionField).range.map θ := by
      rw [hrange]
      exact ⟨a, rfl⟩
    have hb' : algebraMap P.localRing X.functionField b ∈
        (algebraMap Q.localRing Y.functionField).range.map θ := by
      rw [hrange]
      exact ⟨b, rfl⟩
    obtain ⟨y1, -, hy1⟩ := ha
    obtain ⟨y2, -, hy2⟩ := hb'
    refine ⟨y1 / y2, ?_⟩
    rw [map_div₀, hy1, hy2]
  let t : Y.functionField ≃+* X.functionField := RingEquiv.ofBijective θ ⟨θ.injective, hθs⟩
  have H : ∀ a, t a ∈ (algebraMap P.localRing X.functionField).range ↔
      a ∈ (algebraMap Q.localRing Y.functionField).range := fun a => by
    rw [← hrange]
    refine ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
    rintro ⟨b, hb, hba⟩
    obtain rfl := θ.injective hba
    exact hb
  exact divisorialValuation_comap_eq_of_equiv Q P t H

end MMP.Mori.RationalMap.IsBirational
