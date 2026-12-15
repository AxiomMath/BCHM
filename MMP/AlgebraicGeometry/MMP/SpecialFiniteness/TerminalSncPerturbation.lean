module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Divisor.Restriction.Cartier
public import MMP.AlgebraicGeometry.Singularities.Terminal.SncTerminalCoefficients
public import MMP.AlgebraicGeometry.Singularities.Terminal.SncTerminalCriterion
public import MMP.AlgebraicGeometry.Singularities.Snc.EtalePullback
public import MMP.AlgebraicGeometry.Divisor.SmoothDivisorRestriction
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.Algebra.BigOperators.EquivFin

/-!
# Small perturbations keep a terminal restricted snc boundary terminal

Let `X` be a smooth variety, `S` a reduced snc divisor on `X`, `T` a component of `S` and
`Γ₀ ≥ 0` a divisor supported on `S` with `coeff_T Γ₀ = 1` and all other coefficients `< 1`, such
that `(T, (Γ₀ - T)|_T)` is terminal. Then there is `μ > 0` such that for every reduced divisor `H`
without common components with `S` and with `S + H` snc, and every `D ≥ 0` with `coeff_T D = 0`,
`Supp D ⊆ Supp S ∪ Supp H` and all coefficients `< μ`, the pair `(T, (Γ₀ + D - T)|_T)` is
terminal.

Every component `G ≠ T` of an snc divisor containing `T` meets `T` transversally, so `G|_T` is the
reduced divisor `G ∩ T`, and each prime divisor of `T` lies on at most one such `G`. Hence
`(Γ₀ + D - T)|_T` is supported on an snc divisor of `T`, with coefficients `γ_Q + d_Q`, and the
criterion `BCHM.isTerminalPair_of_isSNCDivisor` applies once `2μ` is smaller than the gaps
`1 - γ_Q` and `1 - γ_Q - γ_{Q'}` of the terminal pair `(T, (Γ₀ - T)|_T)`, which are positive by
`BCHM.IsTerminalPair.coeff_add_coeff_lt_one`.

## Main results

* `BCHM.exists_pos_forall_isTerminalPair_isRestriction_add`: the margin `μ`.

## Implementation notes

The prime divisor `T` is regarded as a scheme through a closed immersion `j : Z ⟶ X` of an
integral normal scheme with image `T`, as in the results about `Mori.RDivisor.IsRestriction`; the
restrictions are restrictions along `j`, and since a restriction exists and is unique
(`Mori.RDivisor.existsUnique_isRestriction`), "the restriction is terminal" is stated as "some
restriction is a terminal pair". In [BCHM] `Γ₀` is a `ℚ`-divisor; the statement is made for an
`ℝ`-divisor. The reduced divisor with support `Supp S ∪ Supp H` is `S + H`; that `H` is reduced
follows from `S + H` being snc (hence reduced) and the supports being disjoint, so it is not a
separate hypothesis. The base field is algebraically closed of characteristic zero, the setting of
`BCHM.IsTerminalPair.coeff_add_coeff_lt_one`; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

section Aux

/-- A closed immersion from a reduced scheme onto the support of a prime divisor `P` has kernel the
ideal sheaf of `P`. -/
private theorem ker_eq_idealSheaf_of_range_eq' {X T : Scheme.{u}} (j : T ⟶ X)
    [IsClosedImmersion j] [IsReduced T] (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) : j.ker = P.idealSheaf := by
  have : IsReduced P.idealSheaf.subscheme := by have := P.integral; infer_instance
  rw [← MMP.Positivity.vanishingIdeal_support_of_isReduced P.idealSheaf,
    ← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot,
    ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext1
  simp only [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_top,
    Set.image_univ]
  change closure (Set.range j.base) = (P.support : Set X)
  rw [hP, P.support_eq_closure, closure_closure]

/-- A closed immersion from a reduced scheme onto the support of a prime divisor `P` factors
through an isomorphism with the reduced subscheme of `P`. -/
private theorem exists_iso_subscheme {X Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    [IsReduced Z] (P : Mori.PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X)) :
    ∃ e : Z ≅ P.idealSheaf.subscheme, e.hom ≫ P.idealSheaf.subschemeι = j := by
  have hk : P.idealSheaf.subschemeι.ker = j.ker := by
    rw [ker_eq_idealSheaf_of_range_eq' j P hP, Scheme.IdealSheafData.ker_subschemeι]
  have := IsClosedImmersion.isIso_lift P.idealSheaf.subschemeι j hk
  exact ⟨asIso (IsClosedImmersion.lift P.idealSheaf.subschemeι j hk.le),
    IsClosedImmersion.lift_fac P.idealSheaf.subschemeι j hk.le⟩

/-- An isomorphism of schemes is an isomorphism of the specialization orders. -/
private noncomputable def schemeOrderIso {Z Y : Scheme.{u}} (e : Z ≅ Y) : Z ≃o Y where
  toEquiv := ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).toEquiv)
  map_rel_iff' := by
    intro a b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isInducing.specializes_iff

private theorem coheight_iso {Z Y : Scheme.{u}} (e : Z ≅ Y) (x : Z) :
    Order.coheight (e.hom x) = Order.coheight x :=
  Order.coheight_orderIso (schemeOrderIso e) x

/-- The transport of a prime divisor along an isomorphism. -/
private noncomputable def primeDivisorMapIso {Z Y : Scheme.{u}} (e : Z ≅ Y)
    (Q : Mori.PrimeDivisor Z) : Mori.PrimeDivisor Y :=
  PrimeDivisor.ofCoheightOne (e.hom Q.genericPoint)
    (by rw [coheight_iso, Q.coheight_genericPoint])

private theorem genericPoint_primeDivisorMapIso {Z Y : Scheme.{u}} (e : Z ≅ Y)
    (Q : Mori.PrimeDivisor Z) :
    (primeDivisorMapIso e Q).genericPoint = e.hom Q.genericPoint :=
  PrimeDivisor.genericPoint_ofCoheightOne _ _

/-- The length of a quotient by an ideal is invariant under a ring isomorphism. -/
private theorem length_quotient_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (J : Ideal R) :
    Module.length S (S ⧸ J.map (φ : R →+* S)) = Module.length R (R ⧸ J) := by
  let σ : R →+* S := φ
  haveI : RingHomSurjective σ := ⟨φ.surjective⟩
  let ψ : S →+* R := φ.symm
  haveI : RingHomInvPair σ ψ := ⟨by ext; simp [σ, ψ], by ext; simp [σ, ψ]⟩
  haveI : RingHomInvPair ψ σ := ⟨by ext; simp [σ, ψ], by ext; simp [σ, ψ]⟩
  let q : (R ⧸ J) ≃ₛₗ[σ] (S ⧸ J.map σ) :=
    { (Ideal.quotientEquiv J (J.map σ) φ rfl).toAddEquiv with
      map_smul' := by
        intro r x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h1 : r • (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (r * x) := rfl
        simp only [RingEquiv.toAddEquiv_eq_coe, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
          EquivLike.coe_coe]
        rw [h1]
        simp [σ]
        rfl }
  rw [Module.length_eq_height, Module.length_eq_height]
  have h := Order.height_orderIso (Submodule.orderIsoMapComap q) (⊤ : Submodule R (R ⧸ J))
  rw [← h]
  congr 1
  simp [Submodule.orderIsoMapComap]

private theorem length_stalk_comp_iso {X Y Z : Scheme.{u}} (e : Z ≅ Y) (f : Y ⟶ X)
    (E : Mori.PrimeDivisor X) (η : Z) (p : Y) (h : p = e.hom η) :
    Module.length (Z.presheaf.stalk η) (Z.presheaf.stalk η ⧸
      (E.idealSheaf.stalkIdeal ((e.hom ≫ f) η)).map ((e.hom ≫ f).stalkMap η).hom) =
    Module.length (Y.presheaf.stalk p) (Y.presheaf.stalk p ⧸
      (E.idealSheaf.stalkIdeal (f p)).map (f.stalkMap p).hom) := by
  subst h
  haveI : IsOpenImmersion e.hom := inferInstance
  haveI : IsIso (e.hom.stalkMap η) := inferInstanceAs <| IsIso (e.hom.toLRSHom.stalkMap η)
  let φ : Y.presheaf.stalk (e.hom η) ≃+* Z.presheaf.stalk η :=
    RingEquiv.ofBijective (e.hom.stalkMap η).hom (ConcreteCategory.bijective_of_isIso _)
  have hφ : (φ : _ →+* _) = (e.hom.stalkMap η).hom := rfl
  have hc : (e.hom ≫ f).stalkMap η = f.stalkMap (e.hom η) ≫ e.hom.stalkMap η :=
    Scheme.Hom.stalkMap_comp _ _ _
  have hmap : Ideal.map ((e.hom ≫ f).stalkMap η).hom (E.idealSheaf.stalkIdeal ((e.hom ≫ f) η)) =
      Ideal.map (φ : _ →+* _)
        (Ideal.map (f.stalkMap (e.hom η)).hom (E.idealSheaf.stalkIdeal (f (e.hom η)))) := by
    rw [Ideal.map_map, hφ]
    exact congrArg (fun g => Ideal.map g (E.idealSheaf.stalkIdeal (f (e.hom η))))
      (congrArg CommRingCat.Hom.hom hc)
  rw [hmap]
  exact length_quotient_eq φ _

/-- The local intersection length along an isomorphism followed by `f` is that along `f` of the
transported prime divisor. -/
private theorem intersectionLength_comp_iso {X Y Z : Scheme.{u}} (e : Z ≅ Y) (f : Y ⟶ X)
    (E : Mori.PrimeDivisor X) (Q : Mori.PrimeDivisor Z) :
    E.intersectionLength (e.hom ≫ f) Q = E.intersectionLength f (primeDivisorMapIso e Q) := by
  unfold Mori.PrimeDivisor.intersectionLength
  congr 1
  exact length_stalk_comp_iso e f E Q.genericPoint _ (genericPoint_primeDivisorMapIso e Q)

private theorem exists_pos_le_of_finset (F : Finset ℝ) (hF : ∀ x ∈ F, 0 < x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ F, m ≤ x := by
  classical
  by_cases h : F.Nonempty
  · exact ⟨F.min' h, hF _ (F.min'_mem h), fun x hx => F.min'_le x hx⟩
  · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- A uniform margin below the gaps of a finitely supported function. -/
private theorem exists_margin {ι : Type*} (M : ι → ι → Prop) (ψ : ι →₀ ℝ)
    (h1 : ∀ Q, ψ Q < 1)
    (h2 : ∀ Q Q', Q ≠ Q' → M Q Q' → ψ Q ≠ 0 → ψ Q' ≠ 0 → ψ Q + ψ Q' < 1) :
    ∃ μ : ℝ, 0 < μ ∧ 2 * μ < 1 ∧ (∀ Q, ψ Q + 2 * μ < 1) ∧
      ∀ Q Q', Q ≠ Q' → M Q Q' → ψ Q + ψ Q' + 2 * μ < 1 := by
  classical
  set s := ψ.support with hs
  set F : Finset ℝ := insert 1 (s.image (fun Q => 1 - ψ Q) ∪
    ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ M p.1 p.2)).image
      (fun p => 1 - ψ p.1 - ψ p.2)) with hF
  have hFpos : ∀ x ∈ F, 0 < x := by
    intro x hx
    rw [hF, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with rfl | ⟨Q, -, rfl⟩ | ⟨p, hp, rfl⟩
    · exact one_pos
    · linarith [h1 Q]
    · rw [Finset.mem_filter, Finset.mem_product] at hp
      have := h2 p.1 p.2 hp.2.1 hp.2.2 (Finsupp.mem_support_iff.mp hp.1.1)
        (Finsupp.mem_support_iff.mp hp.1.2)
      linarith
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_of_finset F hFpos
  have hm1 : m ≤ 1 := hmF 1 (by simp [hF])
  have hmQ : ∀ Q ∈ s, m ≤ 1 - ψ Q := fun Q hQ => hmF _ (by
    rw [hF, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image_of_mem _ hQ)))
  have hmP : ∀ Q ∈ s, ∀ Q' ∈ s, Q ≠ Q' → M Q Q' → m ≤ 1 - ψ Q - ψ Q' :=
    fun Q hQ Q' hQ' hne hM => hmF _ (by
      rw [hF, Finset.mem_insert, Finset.mem_union]
      refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨(Q, Q'), ?_, rfl⟩))
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hQ, hQ'⟩, hne, hM⟩)
  refine ⟨m / 4, by positivity, by linarith, fun Q => ?_, fun Q Q' hne hM => ?_⟩
  · by_cases hQ : Q ∈ s
    · linarith [hmQ Q hQ]
    · have : ψ Q = 0 := Finsupp.notMem_support_iff.mp hQ
      rw [this]; linarith
  · by_cases hQ : Q ∈ s <;> by_cases hQ' : Q' ∈ s
    · linarith [hmP Q hQ Q' hQ' hne hM]
    · have : ψ Q' = 0 := Finsupp.notMem_support_iff.mp hQ'
      rw [this]; linarith [hmQ Q hQ]
    · have : ψ Q = 0 := Finsupp.notMem_support_iff.mp hQ
      rw [this]; linarith [hmQ Q' hQ']
    · have h0 : ψ Q = 0 := Finsupp.notMem_support_iff.mp hQ
      have h0' : ψ Q' = 0 := Finsupp.notMem_support_iff.mp hQ'
      rw [h0, h0']; linarith

/-- A combination with at most one nonzero natural weight, all values in `[0, μ)`. -/
private theorem sum_mul_lt_of_sum_le_one {ι : Type*} (s : Finset ι) (c : ι → ℕ) (a : ι → ℝ)
    (μ : ℝ) (hμ : 0 < μ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha : ∀ i ∈ s, a i < μ)
    (hc : ∑ i ∈ s, c i ≤ 1) :
    0 ≤ ∑ i ∈ s, (c i : ℝ) * a i ∧ ∑ i ∈ s, (c i : ℝ) * a i < μ := by
  classical
  by_cases h : ∃ i ∈ s, c i ≠ 0
  · obtain ⟨i, hi, hci⟩ := h
    have hother : ∀ j ∈ s, j ≠ i → c j = 0 := by
      intro j hj hji
      have := Finset.add_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi hj (Ne.symm hji)
      omega
    have hci1 : c i = 1 := by
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi
      omega
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [hother j hj hji]; simp), hci1]
    simp only [Nat.cast_one, one_mul]
    exact ⟨ha0 i hi, ha i hi⟩
  · push Not at h
    rw [Finset.sum_eq_zero (fun i hi => by rw [h i hi]; simp)]
    exact ⟨le_rfl, hμ⟩

end Aux

section Key

variable {Z X : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ X) {T : Mori.PrimeDivisor X}

/-- A closed immersion onto a prime divisor maps the generic point to the generic point. -/
private theorem map_genericPoint_eq (hj : Set.range j.base = (T.support : Set X)) :
    j (genericPoint Z) = T.genericPoint := by
  have hξ : T.genericPoint ∈ Set.range j.base := by
    rw [hj, AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (genericPoint Z) ⤳ T.genericPoint := by
    rw [← hs]; exact j.base.hom.map_specializes (genericPoint_specializes s)
  have h2 : j (genericPoint Z) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hj, AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure]
    at h2
  exact (h1.antisymm h2).eq

private theorem componentGenericPoint_eq (Z' : irreducibleComponents Z) :
    componentGenericPoint Z Z' = genericPoint Z := by
  have hZ' : Z'.1 = Set.univ := by
    have h : Z'.1 ∈ ({Set.univ} : Set (Set Z)) := by
      rw [← irreducibleComponents_eq_singleton]; exact Z'.2
    exact h
  exact (isGenericPoint_componentGenericPoint Z Z').eq (hZ' ▸ genericPoint_spec Z)

private theorem map_eq_of_coheight_eq_zero (hj : Set.range j.base = (T.support : Set X))
    (s : Z) (hs : Order.coheight s = 0) : j s = T.genericPoint := by
  have hmax : IsMax s := Order.coheight_eq_zero.mp hs
  have hle : s ≤ genericPoint Z := Scheme.le_iff_specializes.mpr (genericPoint_specializes s)
  have : s = genericPoint Z :=
    ((genericPoint_specializes s).antisymm (Scheme.le_iff_specializes.mp (hmax hle))).eq.symm
  rw [this]
  exact map_genericPoint_eq j hj

private theorem map_notMem_support (hj : Set.range j.base = (T.support : Set X))
    {G : Mori.PrimeDivisor X} (hG : G ≠ T) (s : Z) (hs : Order.coheight s = 0) :
    j s ∉ G.support := by
  intro h
  rw [map_eq_of_coheight_eq_zero j hj s hs] at h
  have := Mori.PrimeDivisor.eq_genericPoint_of_mem_support G h T.coheight_genericPoint
  exact hG (AlgebraicGeometry.PrimeDivisor.genericPoint_injective this).symm

end Key

section Pullback

/-- The prime divisor `G` as a divisor with integer coefficients. -/
private noncomputable abbrev sing {X : Scheme.{u}} (G : Mori.PrimeDivisor X) : Divisor X :=
  Finsupp.single G (1 : ℤ)

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [Smooth sX] [IsIntegral Z] [IsLocallyNoetherian Z]
  [IsNormal Z] [CompactSpace Z] (j : Z ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ sX)]
  {T : Mori.PrimeDivisor X}

include sX in
/-- The pull-back of a prime divisor `G ≠ T` along `j`, with its coefficients. -/
private theorem exists_isPullback_single (hj : Set.range j.base = (T.support : Set X))
    {G : Mori.PrimeDivisor X} (hG : G ≠ T) :
    ∃ hB : ∀ Z' : irreducibleComponents Z, j (componentGenericPoint Z Z') ∉
        (sing G).supp,
      (sing G).IsPullback j hB (DivisorWithCoeffs.restrict j (sing G)) ∧
      ∀ Q, (DivisorWithCoeffs.restrict j (sing G)).coeff Q =
        (G.intersectionLength j Q : ℤ) := by
  classical
  have hcomp : ∀ Z' : irreducibleComponents Z,
      j (componentGenericPoint Z Z') = T.genericPoint := by
    intro Z'; rw [componentGenericPoint_eq]; exact map_genericPoint_eq j hj
  have hB : ∀ Z' : irreducibleComponents Z, j (componentGenericPoint Z Z') ∉
      (sing G).supp := by
    intro Z' h
    rw [DivisorWithCoeffs.mem_supp_iff] at h
    obtain ⟨E, hE, hmem⟩ := h
    have hEG : E = G := by
      by_contra hne
      apply hE
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hne]
    subst hEG
    rw [hcomp] at hmem
    have := Mori.PrimeDivisor.eq_genericPoint_of_mem_support E hmem T.coheight_genericPoint
    exact hG (AlgebraicGeometry.PrimeDivisor.genericPoint_injective this).symm
  haveI : IsNoetherian Z := ⟨⟩
  have hfin : (Function.support (DivisorWithCoeffs.restrictCoeff j (sing G))).Finite := by
    refine DivisorWithCoeffs.finite_support_restrictCoeff j _ (fun E hE s hs => ?_)
    have hEG : E = G := by
      have := Finsupp.support_single_subset hE
      simpa using this
    subst hEG
    exact map_notMem_support j hj hG s hs
  have hcoeff : ∀ Q, (DivisorWithCoeffs.restrict j (sing G)).coeff Q =
      (G.intersectionLength j Q : ℤ) := by
    intro Q
    rw [DivisorWithCoeffs.coeff_restrict j hfin Q, Finsupp.sum_single_index (by simp)]
    simp
  refine ⟨hB, Divisor.isPullback_of_coeff_eq sX j _ hB _ (fun Q => ?_), hcoeff⟩
  rw [hcoeff Q, Finsupp.sum_single_index (by simp)]
  simp

end Pullback

section Snc

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Z : Scheme.{u}}
  {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
  {T : Mori.PrimeDivisor X}

/-- The restriction of the snc divisor `∑_{G ∈ 𝒢} G` to the component `T` is snc and reduced:
here `R` is any divisor on `Z ≅ T` with the coefficients of the restriction. -/
private theorem isSNC_and_coeff_of_iso (hX : Mori.IsVariety k sX) (hsm : IsSmoothScheme sX)
    (𝒢 : Finset (Mori.PrimeDivisor X)) (hT : T ∉ 𝒢)
    (hsnc : DivisorWithCoeffs.IsSNC sX
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢, Finsupp.single G (1 : ℤ)))
    (j : Z ⟶ X) (e : Z ≅ T.idealSheaf.subscheme) (he : e.hom ≫ T.idealSheaf.subschemeι = j)
    (R : Divisor Z) (hR : ∀ Q, R.coeff Q = ∑ G ∈ 𝒢, (G.intersectionLength j Q : ℤ)) :
    R.IsSNC (j ≫ sX) ∧ ∀ Q, R.coeff Q = 0 ∨ R.coeff Q = 1 := by
  classical
  subst he
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  haveI : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  haveI : IsNoetherian X := ⟨⟩
  obtain ⟨hD, hD1⟩ := DivisorWithCoeffs.isSNC_restrictPrimeDivisor_sum_single sX T 𝒢 hT hsnc
  set B : Divisor X := ∑ G ∈ 𝒢, Finsupp.single G (1 : ℤ) with hB
  have hBapp : ∀ E, B.coeff E = if E ∈ 𝒢 then 1 else 0 := by
    intro E
    simp [hB, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hBT : B.coeff T = 0 := by rw [hBapp, if_neg hT]
  have hBsupp : B.support ⊆ 𝒢 := by
    intro E hE
    by_contra h
    have := hBapp E
    rw [if_neg h] at this
    exact (Finsupp.mem_support_iff.mp hE) this
  have hDcoeff : ∀ Q', (B.restrictPrimeDivisor T).coeff Q' =
      ∑ G ∈ 𝒢, (G.intersectionLength T.idealSheaf.subschemeι Q' : ℤ) := by
    intro Q'
    rw [DivisorWithCoeffs.coeff_restrictPrimeDivisor B T hBT Q',
      Finsupp.sum_of_support_subset _ hBsupp _ (fun _ _ => smul_zero _)]
    refine Finset.sum_congr rfl fun G hG => ?_
    have h1 : B G = 1 := by
      have := hBapp G
      rw [if_pos hG, DivisorWithCoeffs.coeff_apply] at this
      exact this
    rw [h1, nsmul_eq_mul, mul_one]
  have hlen : ∀ Q, R.coeff Q = (B.restrictPrimeDivisor T).coeff (primeDivisorMapIso e Q) := by
    intro Q
    rw [hR, hDcoeff]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [intersectionLength_comp_iso]
  refine ⟨?_, fun Q => ?_⟩
  · haveI : Etale e.hom := inferInstance
    have h := DivisorWithCoeffs.IsSNC.of_etale (sZ := T.idealSheaf.subschemeι ≫ sX) e.hom hD
      (F := R) (fun E hE => ⟨primeDivisorMapIso e E, ?_,
        (genericPoint_primeDivisorMapIso e E).symm⟩)
    · simpa [Category.assoc] using h
    · rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, ← hlen]
      exact (Finsupp.mem_support_iff.mp hE)
  · rw [hlen]
    by_cases hQ : primeDivisorMapIso e Q ∈ (B.restrictPrimeDivisor T).support
    · exact Or.inr (hD1 _ hQ)
    · left
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.mp hQ

end Snc

section Assembly

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [Smooth sX] [IsIntegral Z] [IsLocallyNoetherian Z]
  [IsNormal Z] [CompactSpace Z] (j : Z ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ sX)]
  {T : Mori.PrimeDivisor X}

include sX in
/-- A real combination of prime divisors different from `T` has the restriction given by the
combination of their pull-backs; it is `ℝ`-Cartier. -/
private theorem isRestriction_sum (hcart : ∀ D : Divisor X, D.IsCartier)
    (hj : Set.range j.base = (T.support : Set X)) (𝒢 : Finset (Mori.PrimeDivisor X))
    (hT : T ∉ 𝒢) (r : Mori.PrimeDivisor X → ℝ) (D : RDivisor X)
    (hD : D = ∑ G ∈ 𝒢, r G • Divisor.toRDivisor (sing G)) :
    D.IsRestriction j T
      (∑ G ∈ 𝒢, r G • Divisor.toRDivisor (DivisorWithCoeffs.restrict j (sing G))) ∧
    Flips.IsCartierCombination D := by
  classical
  have hP : ∀ G ∈ 𝒢, ∃ hB : ∀ Z' : irreducibleComponents Z, j (componentGenericPoint Z Z') ∉
        (sing G).supp,
      (sing G).IsPullback j hB (DivisorWithCoeffs.restrict j (sing G)) :=
    fun G hG => by
      obtain ⟨hB, hpb, -⟩ := exists_isPullback_single sX j hj (ne_of_mem_of_not_mem hG hT)
      exact ⟨hB, hpb⟩
  have hne : ∀ i : Fin 𝒢.card, ((𝒢.equivFin.symm i : 𝒢) : Mori.PrimeDivisor X) ≠ T := fun i h =>
    hT (h ▸ (𝒢.equivFin.symm i).2)
  refine ⟨⟨𝒢.card, fun i => r (𝒢.equivFin.symm i : 𝒢),
    fun i => sing (𝒢.equivFin.symm i : 𝒢),
    fun i => DivisorWithCoeffs.restrict j (sing (𝒢.equivFin.symm i : 𝒢)),
    fun i => hcart _, fun i => ?_, ?_, fun i => hP _ (𝒢.equivFin.symm i).2, ?_⟩,
    ⟨𝒢.card, fun i => r (𝒢.equivFin.symm i : 𝒢), fun i => sing (𝒢.equivFin.symm i : 𝒢),
      fun i => hcart _, ?_⟩⟩
  · simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm (hne i)]
  · rw [hD]
    exact (𝒢.sum_equivFin_symm fun G => r G • Divisor.toRDivisor (sing G)).symm
  · exact (𝒢.sum_equivFin_symm
      fun G => r G • Divisor.toRDivisor (DivisorWithCoeffs.restrict j (sing G))).symm
  · rw [hD]
    exact (𝒢.sum_equivFin_symm fun G => r G • Divisor.toRDivisor (sing G)).symm

end Assembly

section Zdata

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Z : Scheme.{u}}
  {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
  {T : Mori.PrimeDivisor X}

private theorem isSNC_single_add_sum {Y W : Scheme.{u}} {f : Y ⟶ W} {A : Divisor Y}
    (hA : DivisorWithCoeffs.IsSNC f A) (T : Mori.PrimeDivisor Y)
    (𝒢 : Finset (Mori.PrimeDivisor Y)) (hT : T ∈ A.support) (h : ∀ G ∈ 𝒢, G ∈ A.support) :
    DivisorWithCoeffs.IsSNC f
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢, Finsupp.single G (1 : ℤ)) := by
  classical
  refine hA.of_support_subset fun E hE => ?_
  by_cases hET : E = T
  · rw [hET]; exact hT
  by_cases hEG : E ∈ 𝒢
  · exact h E hEG
  exfalso
  apply Finsupp.mem_support_iff.mp hE
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.finset_sum_apply, if_neg (Ne.symm hET),
    Finset.sum_eq_zero (fun G hG => by
      rw [Finsupp.single_apply, if_neg (by rintro rfl; exact hEG hG)]), add_zero]

/-- A reduced effective divisor which is snc in the sense of `Mori.DivisorWithCoeffs.IsSNC` is snc
in the sense of `Flips.IsSNCDivisor`. -/
private theorem flips_isSNCDivisor_of_isSNC {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    {D : Divisor Y} (hD : DivisorWithCoeffs.IsSNC sY D)
    (hred : MMP.Intersection.IsReducedEffective D) :
    MMP.Flips.IsSNCDivisor sY D := ⟨hred, hD.1, fun x _ => hD.2 x⟩

/-- The restrictions to `T` of the components of an snc divisor through `T`: the sum of
intersection lengths is at most one, and the sum of the pull-backs is an snc divisor. -/
private theorem exists_restrict_data (hX : Mori.IsVariety k sX) (hsm : IsSmoothScheme sX)
    (j : Z ⟶ X) [IsClosedImmersion j] (hj : Set.range j.base = (T.support : Set X))
    [Smooth (j ≫ sX)] (e : Z ≅ T.idealSheaf.subscheme)
    (he : e.hom ≫ T.idealSheaf.subschemeι = j)
    (𝒢 : Finset (Mori.PrimeDivisor X)) (hT : T ∉ 𝒢)
    (hsnc : DivisorWithCoeffs.IsSNC sX
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢, Finsupp.single G (1 : ℤ))) :
    (∀ Q, ∑ G ∈ 𝒢, G.intersectionLength j Q ≤ 1) ∧
    ∃ R : Divisor Z, R.IsSNC (j ≫ sX) ∧ MMP.Intersection.IsReducedEffective R ∧
      ∀ Q, R.coeff Q = ∑ G ∈ 𝒢, (G.intersectionLength j Q : ℤ) := by
  classical
  haveI : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  have hcoeff : ∀ G ∈ 𝒢, ∀ Q, (DivisorWithCoeffs.restrict j (sing G)).coeff Q =
      (G.intersectionLength j Q : ℤ) := fun G hG Q => by
    obtain ⟨-, -, h⟩ := exists_isPullback_single sX j hj (ne_of_mem_of_not_mem hG hT)
    exact h Q
  set R : Divisor Z := ∑ G ∈ 𝒢, DivisorWithCoeffs.restrict j (sing G) with hRdef
  have hR : ∀ Q, R.coeff Q = ∑ G ∈ 𝒢, (G.intersectionLength j Q : ℤ) := by
    intro Q
    rw [hRdef, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [← DivisorWithCoeffs.coeff_apply]
    exact hcoeff G hG Q
  obtain ⟨hsncR, h01⟩ := isSNC_and_coeff_of_iso hX hsm 𝒢 hT hsnc j e he R hR
  refine ⟨fun Q => ?_, R, hsncR, h01, hR⟩
  have h := h01 Q
  rw [hR] at h
  have h' : ((∑ G ∈ 𝒢, G.intersectionLength j Q : ℕ) : ℤ) = 0 ∨
      ((∑ G ∈ 𝒢, G.intersectionLength j Q : ℕ) : ℤ) = 1 := by
    push_cast
    exact h
  rcases h' with h' | h'
  · omega
  · omega

end Zdata

section Coefficients

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]

/-- The coefficient of a real combination of divisors. -/
private theorem coeff_sum_smul_toRDivisor' {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (L : ι → Divisor Y) (Q : Mori.PrimeDivisor Y) :
    (∑ G ∈ s, r G • Divisor.toRDivisor (L G)).coeff Q = ∑ G ∈ s, r G * ((L G).coeff Q : ℝ) := by
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, smul_eq_mul]

/-- An `ℝ`-divisor supported on a finite set of prime divisors is the sum of its multiples. -/
private theorem eq_sum_coeff_smul (𝒢 : Finset (Mori.PrimeDivisor Y)) (D : RDivisor Y)
    (hD : ∀ P, P ∉ 𝒢 → D.coeff P = 0) :
    D = ∑ G ∈ 𝒢, D.coeff G • Divisor.toRDivisor (sing G) := by
  classical
  ext P
  have h := coeff_sum_smul_toRDivisor' 𝒢 (fun G => D.coeff G) (fun G => sing G) P
  rw [h]
  have hs : ∀ G, ((sing G).coeff P : ℝ) = if G = P then 1 else 0 := fun G => by
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
  simp only [hs, mul_ite, mul_one, mul_zero]
  by_cases hP : P ∈ 𝒢
  · rw [Finset.sum_ite_eq' 𝒢 P, if_pos hP]
  · rw [Finset.sum_ite_eq' 𝒢 P, if_neg hP]
    exact hD P hP

end Coefficients

/-- **Small perturbations keep a terminal restricted snc boundary terminal.** Let `X` be a smooth
variety over an algebraically closed field of characteristic zero, `S` an snc divisor on `X`, `T`
a component of `S`, `j : Z ⟶ X` a closed immersion of an integral normal scheme with image `T`,
and `Γ₀ ≥ 0` an `ℝ`-divisor supported on `S` with `coeff_T Γ₀ = 1` and all other coefficients
`< 1`, such that `(Z, (Γ₀ - T)|_Z)` is terminal. Then there is `μ > 0` such that for every divisor
`H` without common components with `S` and with `S + H` snc, and every `ℝ`-divisor `D ≥ 0` with
`coeff_T D = 0`, support in `Supp S ∪ Supp H` and all coefficients `< μ`, the pair
`(Z, (Γ₀ + D - T)|_Z)` is terminal. -/
@[mmp "lem_bsl_bad_terminal_margin"]
public theorem exists_pos_forall_isTerminalPair_isRestriction_add {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsVariety k sX) (hsm : IsSmoothScheme sX) {S : Divisor X}
    (hS : MMP.Flips.IsSNCDivisor sX S) {T : Mori.PrimeDivisor X} (hT : T ∈ S.support)
    {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (j : Z ⟶ X) [IsClosedImmersion j]
    (hj : Set.range j.base = (T.support : Set X))
    {Γ₀ : RDivisor X} (hΓ₀ : 0 ≤ Γ₀) (hΓ₀S : Γ₀.support ⊆ S.support) (hΓ₀T : Γ₀.coeff T = 1)
    (hΓ₀1 : ∀ P, P ≠ T → Γ₀.coeff P < 1)
    (hterm : ∃ Ψ₀ : RDivisor Z, (Γ₀ - Finsupp.single T 1).IsRestriction j T Ψ₀ ∧
      IsTerminalPair (j ≫ sX) Ψ₀) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ H : Divisor X, Disjoint S.support H.support →
      MMP.Flips.IsSNCDivisor sX (S + H) →
      ∀ D : RDivisor X, 0 ≤ D → D.coeff T = 0 →
        (∀ P ∈ D.support, P ∈ S.support ∨ P ∈ H.support) → (∀ P, D.coeff P < μ) →
        ∃ Ψ : RDivisor Z, (Γ₀ + D - Finsupp.single T 1).IsRestriction j T Ψ ∧
          IsTerminalPair (j ≫ sX) Ψ := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX
  haveI hsmX : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  haveI : IsSmoothVariety k sX := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  obtain ⟨e, he⟩ := exists_iso_subscheme j T hj
  have hsmι : Smooth (T.idealSheaf.subschemeι ≫ sX) :=
    MMP.Mori.IsSmoothScheme.smooth (hS.2.1 T hT)
  haveI hZsm : Smooth (j ≫ sX) := by rw [← he, Category.assoc]; infer_instance
  have hZsm' : IsSmoothScheme (j ≫ sX) := (Mori.isSmoothScheme_iff _).2 hZsm
  have hSw : DivisorWithCoeffs.IsSNC sX S := MMP.Flips.IsSNCDivisor.isSNC hXv hsm hS
  obtain ⟨Ψ₀, hΨ₀res, hΨ₀term⟩ := hterm
  obtain ⟨hZnv, -⟩ := hΨ₀term.toIsLogPair
  -- the restricted boundary `Ψ₀`
  set 𝒢S : Finset (Mori.PrimeDivisor X) := S.support.erase T with h𝒢S
  have hT𝒢S : T ∉ 𝒢S := Finset.notMem_erase T _
  have hsncS : DivisorWithCoeffs.IsSNC sX
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢S, Finsupp.single G (1 : ℤ)) :=
    isSNC_single_add_sum hSw T 𝒢S hT (fun G hG => (Finset.mem_erase.mp hG).2)
  obtain ⟨hlenS, RS, hRSsnc, -, hRS⟩ := exists_restrict_data hX hsm j hj e he 𝒢S hT𝒢S hsncS
  have hcΓ : ∀ P, P ≠ T → (Γ₀ - Finsupp.single T 1).coeff P = Γ₀.coeff P := fun P hP => by
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hP]
  have hΓrep : Γ₀ - Finsupp.single T 1 =
      ∑ G ∈ 𝒢S, (Γ₀ - Finsupp.single T 1).coeff G • Divisor.toRDivisor (sing G) := by
    refine eq_sum_coeff_smul 𝒢S _ (fun P hP => ?_)
    by_cases hPT : P = T
    · rw [hPT]
      have h1 : Γ₀ T = 1 := hΓ₀T
      simp [DivisorWithCoeffs.coeff_apply, h1]
    · rw [hcΓ P hPT]
      have hPS : P ∉ S.support := fun h => hP (Finset.mem_erase.mpr ⟨hPT, h⟩)
      exact Finsupp.notMem_support_iff.mp (fun h => hPS (hΓ₀S h))
  obtain ⟨hresS, hcartS⟩ := isRestriction_sum sX j hcart hj 𝒢S hT𝒢S _ _ hΓrep
  have hΨ₀eq : Ψ₀ = ∑ G ∈ 𝒢S, (Γ₀ - Finsupp.single T 1).coeff G •
      Divisor.toRDivisor (DivisorWithCoeffs.restrict j (sing G)) :=
    (RDivisor.existsUnique_isRestriction j T hj _ hcartS
      (by
        have h1 : Γ₀ T = 1 := hΓ₀T
        simp [DivisorWithCoeffs.coeff_apply, h1])).unique hΨ₀res hresS
  have hΨ₀c : ∀ Q, Ψ₀.coeff Q =
      ∑ G ∈ 𝒢S, (G.intersectionLength j Q : ℝ) * Γ₀.coeff G := by
    intro Q
    rw [hΨ₀eq, coeff_sum_smul_toRDivisor']
    refine Finset.sum_congr rfl fun G hG => ?_
    have hGT : G ≠ T := ne_of_mem_of_not_mem hG hT𝒢S
    obtain ⟨-, -, hc⟩ := exists_isPullback_single sX j hj hGT
    rw [hc Q, hcΓ G hGT]
    simp [mul_comm]
  have hΓnn : ∀ G, 0 ≤ Γ₀.coeff G := fun G => by
    simpa [DivisorWithCoeffs.coeff_apply] using hΓ₀ G
  have hΨ₀b : ∀ Q, 0 ≤ Ψ₀.coeff Q ∧ Ψ₀.coeff Q < 1 := fun Q => by
    rw [hΨ₀c]
    exact sum_mul_lt_of_sum_le_one 𝒢S (fun G => G.intersectionLength j Q) Γ₀.coeff 1 one_pos
      (fun G _ => hΓnn G) (fun G hG => hΓ₀1 G (ne_of_mem_of_not_mem hG hT𝒢S)) (hlenS Q)
  have hsncΨ₀ : MMP.Flips.IsSNCDivisor (j ≫ sX) (MMP.Intersection.reducedDivisor Ψ₀) := by
    refine flips_isSNCDivisor_of_isSNC (hRSsnc.of_support_subset ?_)
      (MMP.Intersection.isReducedEffective_reducedDivisorOf _)
    intro Q hQ
    have hQ' : Q ∈ Ψ₀.support := by
      by_contra h
      apply Finsupp.mem_support_iff.mp hQ
      change (MMP.Intersection.reducedDivisorOf Ψ₀.support).coeff Q = 0
      rw [MMP.Intersection.coeff_reducedDivisorOf, if_neg h]
    have hne : Ψ₀.coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQ'
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, hRS Q]
    intro hsum
    apply hne
    rw [hΨ₀c Q]
    refine Finset.sum_eq_zero fun G hG => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => Int.natCast_nonneg _)).mp hsum G hG
    have h0 : G.intersectionLength j Q = 0 := by exact_mod_cast h1
    rw [h0]; simp
  obtain ⟨μ, hμ, hμ1, hμQ, hμP⟩ := exists_margin
    (fun Q Q' : Mori.PrimeDivisor Z => ((Q.support : Set Z) ∩ Q'.support).Nonempty) Ψ₀
    (fun Q => (hΨ₀b Q).2) (fun Q Q' hne hM hQ hQ' =>
      IsTerminalPair.coeff_add_coeff_lt_one hZsm' hsncΨ₀ hΨ₀term hne hQ hQ' hM)
  have hμQ' : ∀ Q : Mori.PrimeDivisor Z, Ψ₀.coeff Q + 2 * μ < 1 := hμQ
  have hμP' : ∀ Q Q' : Mori.PrimeDivisor Z, Q ≠ Q' →
      ((Q.support : Set Z) ∩ Q'.support).Nonempty → Ψ₀.coeff Q + Ψ₀.coeff Q' + 2 * μ < 1 := hμP
  refine ⟨μ, hμ, fun H hdisj hSH D hD0 hDT hDsupp hDμ => ?_⟩
  have hAw : DivisorWithCoeffs.IsSNC sX (S + H) := MMP.Flips.IsSNCDivisor.isSNC hXv hsm hSH
  have hSsub : ∀ P ∈ S.support, P ∈ (S + H).support := by
    intro P hP
    have hH : H P = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hP)
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hH, add_zero]
    exact Finsupp.mem_support_iff.mp hP
  have hHsub : ∀ P ∈ H.support, P ∈ (S + H).support := by
    intro P hP
    have hS0 : S P = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hP)
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hS0, zero_add]
    exact Finsupp.mem_support_iff.mp hP
  set 𝒢A : Finset (Mori.PrimeDivisor X) := (S + H).support.erase T with h𝒢A
  have hT𝒢A : T ∉ 𝒢A := Finset.notMem_erase T _
  have h𝒢SA : 𝒢S ⊆ 𝒢A := fun G hG => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hG
    exact Finset.mem_erase.mpr ⟨h1, hSsub G h2⟩
  have hsncA : DivisorWithCoeffs.IsSNC sX
      (Finsupp.single T (1 : ℤ) + ∑ G ∈ 𝒢A, Finsupp.single G (1 : ℤ)) :=
    isSNC_single_add_sum hAw T 𝒢A (hSsub T hT) (fun G hG => (Finset.mem_erase.mp hG).2)
  obtain ⟨hlenA, RA, hRAsnc, hRAred, hRA⟩ := exists_restrict_data hX hsm j hj e he 𝒢A hT𝒢A hsncA
  have hr : ∀ P, P ≠ T →
      (Γ₀ + D - Finsupp.single T 1).coeff P = Γ₀.coeff P + D.coeff P := fun P hP => by
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hP]
  have hrep : Γ₀ + D - Finsupp.single T 1 = ∑ G ∈ 𝒢A,
      (Γ₀ + D - Finsupp.single T 1).coeff G • Divisor.toRDivisor (sing G) := by
    refine eq_sum_coeff_smul 𝒢A _ (fun P hP => ?_)
    by_cases hPT : P = T
    · rw [hPT]
      have h1 : Γ₀ T = 1 := hΓ₀T
      have h2 : D T = 0 := hDT
      simp [DivisorWithCoeffs.coeff_apply, h1, h2]
    · rw [hr P hPT]
      have hPA : P ∉ (S + H).support := fun h => hP (Finset.mem_erase.mpr ⟨hPT, h⟩)
      have hPS : P ∉ S.support := fun h => hPA (hSsub P h)
      have hPD : P ∉ D.support := fun h => by
        rcases hDsupp P h with h' | h'
        · exact hPS h'
        · exact hPA (hHsub P h')
      have hΓP : Γ₀.coeff P = 0 := Finsupp.notMem_support_iff.mp (fun h => hPS (hΓ₀S h))
      have hDP : D.coeff P = 0 := Finsupp.notMem_support_iff.mp hPD
      rw [hΓP, hDP, add_zero]
  obtain ⟨hresA, -⟩ := isRestriction_sum sX j hcart hj 𝒢A hT𝒢A _ _ hrep
  refine ⟨_, hresA, ?_⟩
  have hΨc : ∀ Q, (∑ G ∈ 𝒢A, (Γ₀ + D - Finsupp.single T 1).coeff G •
        Divisor.toRDivisor (DivisorWithCoeffs.restrict j (sing G))).coeff Q =
      Ψ₀.coeff Q + ∑ G ∈ 𝒢A, (G.intersectionLength j Q : ℝ) * D.coeff G := by
    intro Q
    rw [coeff_sum_smul_toRDivisor']
    have h1 : ∀ G ∈ 𝒢A, (Γ₀ + D - Finsupp.single T 1).coeff G *
        ((((DivisorWithCoeffs.restrict j (sing G)).coeff Q : ℤ)) : ℝ) =
        (G.intersectionLength j Q : ℝ) * Γ₀.coeff G +
          (G.intersectionLength j Q : ℝ) * D.coeff G := by
      intro G hG
      have hGT : G ≠ T := ne_of_mem_of_not_mem hG hT𝒢A
      obtain ⟨-, -, hc⟩ := exists_isPullback_single sX j hj hGT
      rw [hc Q, hr G hGT]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hΨ₀c Q]
    congr 1
    symm
    refine Finset.sum_subset h𝒢SA ?_
    intro G hG hG'
    have hGT : G ≠ T := ne_of_mem_of_not_mem hG hT𝒢A
    have hGS : G ∉ S.support := fun h => hG' (Finset.mem_erase.mpr ⟨hGT, h⟩)
    have : Γ₀.coeff G = 0 := Finsupp.notMem_support_iff.mp (fun h => hGS (hΓ₀S h))
    rw [this, mul_zero]
  have hδ : ∀ Q, 0 ≤ ∑ G ∈ 𝒢A, (G.intersectionLength j Q : ℝ) * D.coeff G ∧
      ∑ G ∈ 𝒢A, (G.intersectionLength j Q : ℝ) * D.coeff G < μ := fun Q =>
    sum_mul_lt_of_sum_le_one 𝒢A (fun G => G.intersectionLength j Q) D.coeff μ hμ
      (fun G _ => by simpa [DivisorWithCoeffs.coeff_apply] using hD0 G) (fun G _ => hDμ G)
      (hlenA Q)
  refine isTerminalPair_of_isSNCDivisor (j ≫ sX) hZnv.1 hZsm'
    (flips_isSNCDivisor_of_isSNC hRAsnc hRAred) ?_ ?_ ?_ ?_
  · intro Q
    rw [hΨc Q]
    exact add_nonneg (hΨ₀b Q).1 (hδ Q).1
  · intro Q hQ
    by_contra hnot
    have hRQ : RA.coeff Q = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.mp hnot
    rw [hRA Q] at hRQ
    have hall : ∀ G ∈ 𝒢A, G.intersectionLength j Q = 0 := fun G hG => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => Int.natCast_nonneg _)).mp hRQ G hG
      exact_mod_cast h1
    apply hQ
    rw [hΨc Q, hΨ₀c Q]
    have h1 : ∑ G ∈ 𝒢S, (G.intersectionLength j Q : ℝ) * Γ₀.coeff G = 0 :=
      Finset.sum_eq_zero fun G hG => by rw [hall G (h𝒢SA hG)]; simp
    have h2 : ∑ G ∈ 𝒢A, (G.intersectionLength j Q : ℝ) * D.coeff G = 0 :=
      Finset.sum_eq_zero fun G hG => by rw [hall G hG]; simp
    rw [h1, h2, add_zero]
  · intro Q hQ
    rw [hΨc Q]
    linarith [hμQ' Q, (hδ Q).2]
  · intro P hP Q hQ hne hmeet
    rw [hΨc P, hΨc Q]
    linarith [hμP' P Q hne hmeet, (hδ P).2, (hδ Q).2]

end MMP.BCHM
