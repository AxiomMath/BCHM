module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoincare
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.Restriction.Cartier
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.PoincareResidueSmoothDivisor
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion

/-!
# The different on a smooth model

Let `Y` be a smooth integral scheme over a field `k`, and `j : T ⟶ Y` a closed immersion of a
smooth integral scheme `T` whose image is the prime divisor `P` of `Y`. Let `σ` be a rational top
form on `Y` and `ρ` a rational top form on `T` such that `ρ` is the residue of `σ` along `T`
(`IsTopFormResidue`). Then for every `ℝ`-divisor `B` on `Y`, the different of `B` on `T` computed
with `(σ, ρ)` (`RDivisor.IsDifferent`) is the restriction `B|_T` of `B` to `T`
(`RDivisor.IsRestriction`). Equivalently, if `Γ` is an `ℝ`-divisor on `Y` with coefficient `1`
along `P`, the different of `Γ - P` on `T` is the restriction `(Γ - P)|_T`.

Since `Y` is smooth, every Weil divisor on `Y` is Cartier. The form `σ` has a simple pole along `P`
(`IsTopFormResidue.coeff_formDivisor_eq_neg_one`), so `div(σ) + P` is a Cartier divisor with
coefficient zero along `P`, and its pull-back to `T` is `div(ρ)`
(`existsUnique_isPoincareResidue_of_ordForm_eq_neg_one`). This pull-back is the restriction
`(div(σ) + P)|_T` (`Divisor.IsPullback.isRestriction_toRDivisor_iff`), and restriction is linear
(`RDivisor.IsRestriction.smul_add_smul`), so `(div(σ) + P + B)|_T = div(ρ) + B|_T`. The different
of `B` is `(div(σ) + P + B)|_T - div(ρ)`, which is therefore `B|_T`.

## Main results

* `RDivisor.isDifferent_iff_isRestriction`: on a smooth model, `Θ` is the different of `B` computed
  with `(σ, ρ)` if and only if `Θ` is a restriction of `B` to `T`.

## Implementation notes

Both the different (`RDivisor.IsDifferent`) and the restriction (`RDivisor.IsRestriction`) are
predicates on a candidate `ℝ`-divisor `Θ` on `T`, so the equality of the different of `B` with
`B|_T` is stated as an equivalence of the two predicates. The boundary is any `ℝ`-divisor `B`.
Either predicate forces the coefficient of `B` along `P` to vanish, so both can hold only when
`B = Γ - P` with `Γ` of coefficient `1` along `P`. The divisor along which the different is taken
is given by the closed immersion `j` with image `P`. The hypothesis `topologicalKrullDim Y = n + 1`
makes `σ` a rational `(n + 1)`-form and `ρ` a rational `n`-form, so both are top forms. The base
field `k` is arbitrary.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Fourfold

open MMP.Mori

/-- On an integral scheme, the order `v_Q` of a unit of the factor `K(X)` is the order of
vanishing of its image in the function field. -/
private theorem ordUnit_eq_ord {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X]
    (Q : Mori.PrimeDivisor X) (v : (X.presheaf.stalk (componentGenericPoint X Q.component))ˣ) :
    Q.ordUnit v = X.ord ((MMP.Positivity.componentToFunctionField Q.component).hom v.val)
      Q.genericPoint := by
  classical
  let φ : (RationalFunctions X)ˣ :=
    (RationalFunctions.unitsEquiv X).symm (Pi.mulSingle Q.component v)
  have hφ : Units.map (RationalFunctions.component X Q.component).toMonoidHom φ = v := by
    ext
    change ((RationalFunctions.unitsEquiv X φ) Q.component).val = v.val
    simp [φ]
  have := MMP.Positivity.ord_eq_ord_componentToFunctionField Q φ
  rw [PrimeDivisor.ord_eq_ordUnit, hφ] at this
  rw [this]
  congr 2
  exact congrArg Units.val hφ

/-- Generization from a stalk to a component, then to the function field, is generization to the
function field. -/
private theorem componentToFunctionField_stalkSpecializes (X : Scheme.{u}) [IsIntegral X]
    (Z : irreducibleComponents X) {x : X} (h : componentGenericPoint X Z ⤳ x)
    (z : X.presheaf.stalk x) :
    (MMP.Positivity.componentToFunctionField Z).hom (X.presheaf.stalkSpecializes h z) =
      algebraMap (X.presheaf.stalk x) X.functionField z :=
  MMP.Mori.algebraMap_stalkSpecializes h z

/-- The image of `(stalkToRationalFunctions X hx).hom z` under `componentToFunctionField Z` is the
image of `z` in the function field. -/
private theorem componentToFunctionField_stalkToRationalFunctions (X : Scheme.{u}) [IsIntegral X]
    {Z : irreducibleComponents X} {x : X} (hx : x ∈ Z.1) (z : X.presheaf.stalk x) :
    (MMP.Positivity.componentToFunctionField Z).hom ((stalkToRationalFunctions X hx).hom z) =
      algebraMap (X.presheaf.stalk x) X.functionField z :=
  componentToFunctionField_stalkSpecializes X Z _ z

/-- If `f b = a` with `f, b ≠ 0`, then `ord f = ord a - ord b`. -/
private theorem ord_eq_sub_of_mul_eq {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {f a b : X.functionField}
    (hf : f ≠ 0) (hb : b ≠ 0) (h : f * b = a) (z : X) : X.ord f z = X.ord a z - X.ord b z := by
  rw [← h, Scheme.ord_mul hf hb]
  ring

/-- For `y ⤳ y'`, a unit `a` of `𝒪_{X,y}` is a fraction `r / s` of elements of `𝒪_{X,y'}`
whose images in `𝒪_{X,y}` are units. -/
private theorem exists_mul_stalkSpecializes_eq {X : Scheme.{u}} {y y' : X} (hsp : y ⤳ y')
    (a : (X.presheaf.stalk y)ˣ) :
    ∃ r s : X.presheaf.stalk y', a.val * X.presheaf.stalkSpecializes hsp s =
      X.presheaf.stalkSpecializes hsp r ∧ IsUnit (X.presheaf.stalkSpecializes hsp s) ∧
      IsUnit (X.presheaf.stalkSpecializes hsp r) := by
  let := (X.presheaf.stalkSpecializes hsp).hom.toAlgebra
  have := MMP.Intersection.isLocalization_stalkSpecializes hsp
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
      (X.presheaf.stalkSpecializes hsp).hom).primeCompl a.val
  have hrs' : a.val * X.presheaf.stalkSpecializes hsp s.val =
      X.presheaf.stalkSpecializes hsp r := by
    rw [← hrs]
    exact IsLocalization.mk'_spec _ r s
  have hsU : IsUnit (X.presheaf.stalkSpecializes hsp s.val) := by
    simpa [Ideal.primeCompl, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using s.2
  exact ⟨r, s, hrs', hsU, hrs' ▸ a.isUnit.mul hsU⟩

/-- For `t ⤳ t'` on an integral `T` and `j : T ⟶ Y`, an element of `𝒪_{Y,j t'}` that becomes a
unit in `𝒪_{Y,j t}` has nonzero image in `𝒪_{T,t'}` and in `K(T)`. -/
private theorem stalkMap_ne_zero_of_isUnit_stalkSpecializes {T Y : Scheme.{u}} [IsIntegral T]
    (j : T ⟶ Y) {t t' : T} (h : t ⤳ t') (hsp : j t ⤳ j t') {x : Y.presheaf.stalk (j t')}
    (hx : IsUnit (Y.presheaf.stalkSpecializes hsp x)) :
    algebraMap (T.presheaf.stalk t') T.functionField ((j.stalkMap t').hom x) ≠ 0 ∧
      (j.stalkMap t').hom x ≠ 0 := by
  have h₁ : IsUnit (algebraMap (T.presheaf.stalk t') T.functionField ((j.stalkMap t').hom x)) := by
    rw [← MMP.Mori.algebraMap_stalkSpecializes h,
      ← Scheme.Hom.stalkSpecializes_stalkMap_apply j _ _ h x]
    exact (hx.map _).map _
  exact ⟨h₁.ne_zero, fun h₀ => h₁.ne_zero (by rw [h₀, map_zero])⟩

/-- If `a = r / s` in `𝒪_{Y,j η}` with `r, s ∈ 𝒪_{Y,j t}` and `η ⤳ t` the generic point of a
component `Z` of `T`, then `j^*a · s = r` in `K(T)`. -/
private theorem componentToFunctionField_stalkMap_mul_eq {T Y : Scheme.{u}} [IsIntegral T]
    (j : T ⟶ Y) {Z : irreducibleComponents T} {t : T} (h : componentGenericPoint T Z ⤳ t)
    (hsp : j (componentGenericPoint T Z) ⤳ j t)
    {a : (Y.presheaf.stalk (j (componentGenericPoint T Z)))ˣ} {r s : Y.presheaf.stalk (j t)}
    (hrs : a.val * Y.presheaf.stalkSpecializes hsp s = Y.presheaf.stalkSpecializes hsp r) :
    (MMP.Positivity.componentToFunctionField Z).hom
      (Units.map (j.stalkMap (componentGenericPoint T Z)).hom.toMonoidHom a).val *
        algebraMap (T.presheaf.stalk t) T.functionField ((j.stalkMap t).hom s) =
      algebraMap (T.presheaf.stalk t) T.functionField ((j.stalkMap t).hom r) := by
  have hcomp : ∀ x, (j.stalkMap _).hom (Y.presheaf.stalkSpecializes hsp x) =
      T.presheaf.stalkSpecializes h ((j.stalkMap t).hom x) := fun x =>
    Scheme.Hom.stalkSpecializes_stalkMap_apply j _ _ h x
  rw [← componentToFunctionField_stalkSpecializes T Z h,
    ← componentToFunctionField_stalkSpecializes T Z h, ← hcomp, ← hcomp, ← hrs, map_mul, map_mul]
  rfl

/-- If `φ` is a local equation of `G` on `U ∋ y'`, `a` the unit of `𝒪_{Y,y}` representing `φ`,
and `a = r / s` with `r, s ∈ 𝒪_{Y,y'}`, then the coefficient of `G` at a prime divisor through `y'`
is `ord r - ord s`. -/
private theorem coeff_eq_ord_sub_ord_of_mul_stalkSpecializes_eq {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {G : Divisor Y} {U : Y.Opens}
    {φ : (RationalFunctions Y)ˣ} (hφ : G.IsLocalEquation U φ) {y y' : Y} (hsp : y ⤳ y')
    (hy'U : y' ∈ U) {a : (Y.presheaf.stalk y)ˣ}
    (ha : (stalkToRationalFunctions Y (mem_pointComponent y)).hom a =
      (φ : RationalFunctions Y) (pointComponent y))
    {r s : Y.presheaf.stalk y'}
    (hrs : a.val * Y.presheaf.stalkSpecializes hsp s = Y.presheaf.stalkSpecializes hsp r)
    (hsU : IsUnit (Y.presheaf.stalkSpecializes hsp s)) {E : Mori.PrimeDivisor Y}
    (hE : y' ∈ E.support) :
    G E = Y.ord (algebraMap (Y.presheaf.stalk y') Y.functionField r) E.genericPoint -
      Y.ord (algebraMap (Y.presheaf.stalk y') Y.functionField s) E.genericPoint := by
  have h₁ := hφ E ⟨y', hE, hy'U⟩
  rw [MMP.Positivity.ord_eq_ord_componentToFunctionField,
    (subsingleton_irreducibleComponents (X := Y)).elim E.component (pointComponent y)] at h₁
  change G.coeff E = _
  rw [h₁, ← ha, componentToFunctionField_stalkToRationalFunctions]
  have hmul : algebraMap (Y.presheaf.stalk y) Y.functionField a.val *
      algebraMap (Y.presheaf.stalk y') Y.functionField s =
      algebraMap (Y.presheaf.stalk y') Y.functionField r := by
    rw [← MMP.Mori.algebraMap_stalkSpecializes hsp, ← MMP.Mori.algebraMap_stalkSpecializes hsp r,
      ← hrs, map_mul]
  refine ord_eq_sub_of_mul_eq ((a.isUnit.map _).ne_zero) ?_ hmul _
  rw [← MMP.Mori.algebraMap_stalkSpecializes hsp]
  exact (hsU.map _).ne_zero

/-- **Restriction to a smooth divisor is the Cartier pull-back.** For a smooth variety `Y` and a
smooth integral `j : T ⟶ Y` of codimension one, the restriction `G|_T` by intersection lengths is
the pull-back `j^*G` of every divisor `G` not containing `T`. -/
private theorem divisor_isPullback_restrict {k : Type u} [Field k] {Y T : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [Smooth sY]
    (j : T ⟶ Y) [IsClosedImmersion j] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    [CompactSpace T] [Smooth (j ≫ sY)] (hcodim : Order.coheight (j (genericPoint T)) = 1)
    (G : Divisor Y) (hG : ∀ W : irreducibleComponents T, j (componentGenericPoint T W) ∉ G.supp) :
    G.IsPullback j hG (G.restrict j) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T := ⟨⟩
  intro U φ hφ Q hQ
  set η := componentGenericPoint T Q.component
  have hηT : η = genericPoint T := componentGenericPoint_eq_genericPoint _
  have hgen : ∀ s : T, Order.coheight s = 0 → s = η := fun s hs => by
    have hle : s ≤ genericPoint T := genericPoint_specializes s
    rw [hηT]
    exact (Specializes.antisymm (Order.coheight_eq_zero.mp hs hle) hle).eq
  have hηQ : η ⤳ Q.genericPoint := Q.specializes_genericPoint
  set y' := j Q.genericPoint
  set y := j η with hydef
  have hsp : y ⤳ y' := j.base.hom.map_specializes hηQ
  have hy'U : y' ∈ U := (Q.genericPoint_mem_iff (j ⁻¹ᵁ U)).mpr hQ
  have hyG : y ∉ G.supp := hG Q.component
  have hpure : ∀ s : T, Order.coheight s = 0 → Order.coheight (j s) = 1 := fun s hs => by
    rw [hgen s hs, hηT]
    exact hcodim
  have hD : ∀ E ∈ G.support, ∀ s : T, Order.coheight s = 0 → j s ≠ E.genericPoint := by
    intro E hE s hs hjs
    rw [hgen s hs] at hjs
    refine hyG (DivisorWithCoeffs.support_subset_supp (Finsupp.mem_support_iff.mp hE) ?_)
    rw [hydef, hjs, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  rw [DivisorWithCoeffs.coeff_restrict_of_pure j G hpure hD Q]
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk (hsp.mem_open U.isOpen hy'U) hyG (mem_pointComponent y)
  rw [pullbackComponent_eq hG hφ _ (mem_pointComponent y) a ha]
  obtain ⟨r, s, hrs, hsU, hrU⟩ := exists_mul_stalkSpecializes_eq hsp a
  rw [ordUnit_eq_ord,
    ord_eq_sub_of_mul_eq (((Units.map (j.stalkMap η).hom.toMonoidHom a).isUnit.map _).ne_zero)
    (stalkMap_ne_zero_of_isUnit_stalkSpecializes j hηQ hsp hsU).1
    (componentToFunctionField_stalkMap_mul_eq j hηQ hsp hrs)]
  obtain ⟨Sr, -, hfr⟩ := Q.ord_stalkMap_eq_sum_intersectionLength_mul_ord sY j r
    (stalkMap_ne_zero_of_isUnit_stalkSpecializes j hηQ hsp hrU).2
  obtain ⟨Ss, -, hfs⟩ := Q.ord_stalkMap_eq_sum_intersectionLength_mul_ord sY j s
    (stalkMap_ne_zero_of_isUnit_stalkSpecializes j hηQ hsp hsU).2
  set S := G.support ∪ Sr ∪ Ss
  rw [hfr S (fun E hE => by simp [S, hE]), hfs S (fun E hE => by simp [S, hE]),
    ← Finset.sum_sub_distrib, Finsupp.sum, Finset.sum_subset (s₁ := G.support) (s₂ := S)
      (fun E hE => by simp [S, hE]) (fun E _ hE => by simp [Finsupp.notMem_support_iff.mp hE])]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hE : j Q.genericPoint ∈ E.support
  · simp only [hE, ↓reduceIte]
    rw [← mul_sub, nsmul_eq_mul,
      coeff_eq_ord_sub_ord_of_mul_stalkSpecializes_eq hφ hsp hy'U ha hrs hsU hE]
  · simp only [hE, ↓reduceIte, PrimeDivisor.intersectionLength_eq_zero_of_notMem j E hE, zero_smul,
      sub_zero]

/-- A closed immersion of an irreducible scheme onto the support of a prime divisor maps the
generic point to the generic point of the divisor. -/
private theorem map_genericPoint_eq {X T : Scheme.{u}} (j : T ⟶ X) [IsClosedImmersion j]
    [IrreducibleSpace T] (P : Mori.PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X)) :
    j (genericPoint T) = P.genericPoint := by
  have h1 : IsGenericPoint (j (genericPoint T)) (P.support : Set X) := by
    have := (genericPoint_spec T).image j.base.hom.continuous
    rwa [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at this
  have h2 : IsGenericPoint P.genericPoint (P.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isGenericPoint_closure
  exact h1.eq h2

/-- The generic point of a prime divisor `P` lies off the support of a divisor in which `P` has
coefficient zero. -/
private theorem genericPoint_notMem_supp_of_coeff_eq_zero {R : Type*} [Zero R] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    {G : DivisorWithCoeffs R X} {P : Mori.PrimeDivisor X} (hG : G.coeff P = 0) :
    P.genericPoint ∉ G.supp := by
  intro h
  obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem
  exact hE hG

end MMP.Fourfold

namespace MMP.Mori

open MMP.Fourfold

/-- **The divisor `div(σ) + P` is Cartier, with pull-back `div(ρ)` to `T`.** On a smooth variety,
if `ρ` is the residue of `σ` along `T`, then `div(σ) + P` is a Cartier divisor not containing `T`
whose pull-back to `T` is `div(ρ)`. -/
private theorem isCartier_and_isPullback_formDivisor_add_single {k : Type u} [Field k]
    {Y T : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] [Smooth sY] {n : ℕ}
    (hdim : topologicalKrullDim Y = n + 1) (j : T ⟶ Y) [IsClosedImmersion j] [Smooth (j ≫ sY)]
    (P : PrimeDivisor Y) (hP : Set.range j.base = (P.support : Set Y))
    {σ : RationalTopForms sY (n + 1)} {ρ : RationalTopForms (j ≫ sY) n}
    (h : IsTopFormResidue sY j σ ρ) :
    (formDivisor sY σ + Finsupp.single P 1).IsCartier ∧
    ∃ hB : ∀ Z : irreducibleComponents T, j (componentGenericPoint T Z) ∉
        (formDivisor sY σ + Finsupp.single P 1).supp,
      (formDivisor sY σ + Finsupp.single P 1).IsPullback j hB (formDivisor (j ≫ sY) ρ) := by
  classical
  have hjT : j (genericPoint T) = P.genericPoint := map_genericPoint_eq j P hP
  have hcgp : ∀ Z : irreducibleComponents T, j (componentGenericPoint T Z) = P.genericPoint :=
    fun Z => by rw [componentGenericPoint_eq_genericPoint, hjT]
  have hsmY : IsSmoothScheme sY := (isSmoothScheme_iff sY).mpr inferInstance
  have hσP : P.ordForm (σ.toPluriForms sY) = -1 := h.coeff_formDivisor_eq_neg_one hjT
  have hσ0 : σ.toPluriForms sY ≠ 0 := fun h0 => by
    rw [h0, PrimeDivisor.ordForm_zero] at hσP
    exact absurd hσP (by decide)
  obtain ⟨η₀, hη₀, -, hdiv, -⟩ :=
    existsUnique_isPoincareResidue_of_ordForm_eq_neg_one sY hdim j P hjT _ hσ0 hσP
  obtain rfl : ρ.toPluriForms (j ≫ sY) = η₀ := (hη₀ _).mp h.isPoincareResidue
  set K : Divisor Y := formDivisor sY σ + Finsupp.single P 1 with hKdef
  have hKP : K.coeff P = 0 := by
    rw [hKdef, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_single_self,
      coeff_topFormDivisor, hσP]
    rfl
  have hKgen : ∀ Z : irreducibleComponents T, j (componentGenericPoint T Z) ∉ K.supp :=
    fun Z => by rw [hcgp]; exact genericPoint_notMem_supp_of_coeff_eq_zero hKP
  have hKpull := divisor_isPullback_restrict sY j (by rw [hjT]; exact P.coheight_genericPoint)
    K hKgen
  have hρK : formDivisor (j ≫ sY) ρ = K.restrict j := hdiv
  exact ⟨isCartier_of_isSmoothScheme hsmY K, hKgen, by rw [hρK]; exact hKpull⟩

/-- **The different on a smooth model.** Let `Y` be a smooth integral scheme of dimension `n + 1`
over a field `k`, `j : T ⟶ Y` a closed immersion of a smooth integral scheme with image the prime
divisor `P`, and `σ`, `ρ` rational top forms on `Y` and on `T` such that `ρ` is the residue of `σ`
along `T`. Then for every `ℝ`-divisor `B` on `Y`, an `ℝ`-divisor `Θ` on `T` is the different of `B`
computed with `(σ, ρ)` if and only if it is a restriction of `B` to `T`. -/
@[mmp "lem_bpr_different_smooth"]
public theorem RDivisor.isDifferent_iff_isRestriction {k : Type u} [Field k] {Y T : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] [Smooth sY] {n : ℕ}
    (hdim : topologicalKrullDim Y = n + 1) (j : T ⟶ Y) [IsClosedImmersion j] [Smooth (j ≫ sY)]
    (P : PrimeDivisor Y) (hP : Set.range j.base = (P.support : Set Y))
    {σ : RationalTopForms sY (n + 1)} {ρ : RationalTopForms (j ≫ sY) n}
    (h : IsTopFormResidue sY j σ ρ) (B : RDivisor Y) (Θ : RDivisor T) :
    RDivisor.IsDifferent sY j P σ ρ B Θ ↔ B.IsRestriction j P Θ := by
  classical
  obtain ⟨hc, hB, hpb⟩ := isCartier_and_isPullback_formDivisor_add_single sY hdim j P hP h
  have hres := ((Divisor.IsPullback.isRestriction_toRDivisor_iff hP hc hpb
    (Divisor.toRDivisor (formDivisor (j ≫ sY) ρ))).mpr rfl)
  have hK : Divisor.toRDivisor (formDivisor sY σ + Finsupp.single P 1) =
      Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single P 1 := by
    ext E
    rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toRDivisor]
    by_cases hE : P = E
    · subst hE
      simp [DivisorWithCoeffs.coeff_single_self]
    · simp [DivisorWithCoeffs.coeff_single_of_ne hE]
  rw [hK] at hres
  unfold RDivisor.IsDifferent
  constructor
  · intro hD
    convert hD.smul_add_smul hres 1 (-1) using 1 <;> module
  · intro hD
    convert hres.smul_add_smul hD 1 1 using 1 <;> module

end MMP.Mori

end
