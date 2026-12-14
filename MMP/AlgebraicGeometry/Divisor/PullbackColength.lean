module

public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick

/-!
# Colengths of pull-backs of prime divisors

Let `P` be a prime divisor of a locally Noetherian normal scheme `Y` whose prime divisors have
principal local equations, and `g : X ⟶ Y` a morphism of such schemes mapping no generic point of
a component of `X` into `P`. The coefficient of the pull-back `g^* P` along a prime divisor `Q` of
`X` is the colength of `𝒪_{X,Q}` modulo the stalk at the generic point of `Q` of the inverse image
ideal `g⁻¹ I_P`. This file proves this, together with the local algebra used to compare such
colengths along étale and smooth morphisms.

If `φ : R → S` is a local homomorphism of discrete valuation rings with `𝔪_R S = 𝔪_S`, then `φ`
sends a uniformizer to a uniformizer, hence preserves the colength of every principal ideal. A
flat local homomorphism of Noetherian local rings with `𝔪_R S = 𝔪_S` preserves the Krull
dimension, by the dimension formula `dim S = dim R + dim S/𝔪_R S`. The condition `𝔪_R S = 𝔪_S`
holds for the stalk maps of a formally unramified morphism locally of finite type, in particular
of an étale morphism.

Two topological facts complete the file: in a closed subset `C` of a quasi-sober space every point
lies on a maximal irreducible subset of `C`, which is closed and has a generic point; and the
coordinate functions of a morphism to a fibre product of two morphisms to affine space agree.

## Main results

* `MMP.Mori.Divisor.IsPullback.coeff_single_eq_length`: the coefficient of `g^* P` along `Q` is
  `length(𝒪_{X,Q} / (g⁻¹ I_P)_Q)`.
* `MMP.length_quotient_eq_of_map_eq_span`: two local homomorphisms `R → S ← R'` of discrete
  valuation rings with `𝔪_R S = 𝔪_S = 𝔪_{R'} S` preserve colengths: if `J S = (φ' a)`, then
  `length(R / J) = length(R' / (a))`.
* `MMP.FormallyUnramified.map_maximalIdeal_stalkMap_eq`: for `g` formally unramified and locally
  of finite type, `𝔪_{g(x)} 𝒪_{X,x} = 𝔪_x`.
* `MMP.ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq`: a flat local homomorphism of Noetherian
  local rings with `𝔪_R S = 𝔪_S` preserves the Krull dimension.
* `MMP.exists_maximal_isIrreducible_superset`: every irreducible subset of `C` lies in a maximal
  irreducible subset of `C`.
* `MMP.exists_maximal_isIrreducible_isGenericPoint`: every point of a closed subset `C` of a
  quasi-sober space lies on a maximal irreducible subset of `C` with a generic point.
* `MMP.comp_pullback_snd_appTop_of_homOfVector`: the coordinates of a morphism to the fibre
  product of `Tm ≫ homOfVector f₀ t` and `homOfVector fV z` agree.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace MMP

/-! ### Discrete valuation rings -/

section DiscreteValuationRing

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S]
  [IsDomain S] [IsDiscreteValuationRing S] (φ : R →+* S)

/-- A homomorphism of discrete valuation rings with `𝔪_R S = 𝔪_S` sends uniformizers to
uniformizers. -/
private theorem irreducible_map_of_map_maximalIdeal_eq
    (hφ : (maximalIdeal R).map φ = maximalIdeal S) {ϖ : R} (hϖ : Irreducible ϖ) :
    Irreducible (φ ϖ) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
    Set.image_singleton]

/-- A homomorphism of discrete valuation rings with `𝔪_R S = 𝔪_S` preserves the colength of
nonzero elements. -/
private theorem ord_map_of_map_maximalIdeal_eq
    (hφ : (maximalIdeal R).map φ = maximalIdeal S) {t : R} (ht : t ≠ 0) :
    Ring.ord S (φ t) = Ring.ord R t := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' := irreducible_map_of_map_maximalIdeal_eq φ hφ hϖ
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hϖ
  have h : ϖ ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  have h' : φ ϖ ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hϖ'.ne_zero
  rw [map_mul, map_pow, Ring.ord_mul S (pow_mem h' n), Ring.ord_mul R (pow_mem h n),
    Ring.ord_pow h', Ring.ord_pow h, Ring.ord_of_isUnit (u.isUnit.map φ),
    Ring.ord_of_isUnit u.isUnit, Ring.ord_of_irreducible hϖ, Ring.ord_of_irreducible hϖ']

/-- A homomorphism of discrete valuation rings with `𝔪_R S = 𝔪_S` sends nonzero elements to
nonzero elements. -/
private theorem map_ne_zero_of_map_maximalIdeal_eq
    (hφ : (maximalIdeal R).map φ = maximalIdeal S) {t : R} (ht : t ≠ 0) : φ t ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hϖ
  rw [map_mul, map_pow]
  exact mul_ne_zero (u.isUnit.map φ).ne_zero
    (pow_ne_zero _ (irreducible_map_of_map_maximalIdeal_eq φ hφ hϖ).ne_zero)

/-- Let `φ : R → S` and `φ' : R' → S` be homomorphisms of discrete valuation rings with
`𝔪_R S = 𝔪_S = 𝔪_{R'} S`. If an ideal `J` of `R` generates the ideal `(φ' a)` of `S` with
`a ≠ 0`, then `R / J` and `R' / (a)` have the same length. -/
theorem length_quotient_eq_of_map_eq_span {R' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] (φ' : R' →+* S)
    (hφ : (maximalIdeal R).map φ = maximalIdeal S)
    (hφ' : (maximalIdeal R').map φ' = maximalIdeal S)
    {J : Ideal R} {a : R'} (ha : a ≠ 0) (hJ : J.map φ = Ideal.span {φ' a}) :
    Module.length R (R ⧸ J) = Module.length R' (R' ⧸ Ideal.span {a}) := by
  obtain ⟨t, rfl⟩ : ∃ t, J = Ideal.span {t} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator J).symm⟩
  rw [Ideal.map_span, Set.image_singleton] at hJ
  have ht : t ≠ 0 := by
    rintro rfl
    exact map_ne_zero_of_map_maximalIdeal_eq φ' hφ' ha
      (Ideal.span_singleton_eq_bot.mp (by rw [← hJ, map_zero, Ideal.span_singleton_eq_bot]))
  have h : Ring.ord S (φ t) = Ring.ord S (φ' a) := by
    unfold Ring.ord
    rw [hJ]
  rwa [ord_map_of_map_maximalIdeal_eq φ hφ ht, ord_map_of_map_maximalIdeal_eq φ' hφ' ha] at h

end DiscreteValuationRing

/-! ### Stalk maps with `𝔪_R S = 𝔪_S` -/

/-- For a formally unramified morphism `g` locally of finite type (e.g. an étale morphism), the
maximal ideal of `𝒪_{X,x}` is generated by that of `𝒪_{Y,g(x)}`. -/
theorem FormallyUnramified.map_maximalIdeal_stalkMap_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [FormallyUnramified g] [LocallyOfFiniteType g] (x : X) :
    (maximalIdeal (Y.presheaf.stalk (g.base x))).map (g.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  algebraize [(g.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g.base x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap x).hom
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g.base x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap g x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g.base x)) (X.presheaf.stalk x) :=
    AlgebraicGeometry.FormallyUnramified.stalkMap g x
  exact (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq.mp this).2

/-- A flat local homomorphism `φ : R → S` of Noetherian local rings with `𝔪_R S = 𝔪_S` preserves
the Krull dimension: `dim S = dim R + dim S/𝔪_R S` and the closed fibre is a field. -/
theorem ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] (φ : R →+* S)
    [IsLocalHom φ] (hflat : φ.Flat) (hmap : (maximalIdeal R).map φ = maximalIdeal S) :
    ringKrullDim S = ringKrullDim R := by
  algebraize [φ]
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap _ _)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R)
    (maximalIdeal S)
  rw [show (maximalIdeal R).map (algebraMap R S) = maximalIdeal S from hmap,
    Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

/-! ### The coefficient of the pull-back of a prime divisor -/

namespace Mori

/-- **The coefficient of the pull-back of a prime divisor is a colength.** If the prime divisors
of `Y` have principal local equations and `E = g^* P` for a prime divisor `P` of `Y`, then the
coefficient of `E` along a prime divisor `Q` of `X` is `length(𝒪_{X,Q} / (g⁻¹ I_P)_Q)`.
Compare `MMP.Mori.isPullback_single_of_comap`, which builds `g^* P` from these colengths when `X`
is quasi-compact. -/
theorem Divisor.IsPullback.coeff_single_eq_length {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (hsm : HasPrincipalLocalEquations Y) (g : X ⟶ Y) (P : PrimeDivisor Y)
    (hgen : ∀ C : irreducibleComponents X,
      g (componentGenericPoint X C) ∉ DivisorWithCoeffs.supp (Finsupp.single P (1 : ℤ)))
    {E : Divisor X} (hE : Divisor.IsPullback g (Finsupp.single P (1 : ℤ)) hgen E)
    (Q : PrimeDivisor X) :
    E.coeff Q = ((Module.length (X.presheaf.stalk Q.genericPoint)
      (X.presheaf.stalk Q.genericPoint ⧸
        IdealSheafData.stalk (P.idealSheaf.comap g) Q.genericPoint)).toNat : ℤ) := by
  obtain ⟨U, hyU, s, φ, hgerm, hloc, hideal⟩ := hsm P (g Q.genericPoint)
  have hQU : Q.genericPoint ∈ g ⁻¹ᵁ (U : Y.Opens) := hyU
  have hE' : (Q.support ∩ g ⁻¹ᵁ (U : Y.Opens)).Nonempty := (Q.genericPoint_mem_iff _).mp hQU
  rw [hE U φ hloc Q hE']
  have hst : ∀ (x : Y) (hx : x ∈ (U : Y.Opens)),
      P.idealSheaf.stalkIdeal x = Ideal.span {(Y.presheaf.germ U x hx).hom s} := by
    intro x hx
    rw [Scheme.IdealSheafData.stalkIdeal_eq_stalk,
      AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ x U hx, hideal, Ideal.map_span,
      Set.image_singleton]
  set t : Q.localRing := (g.stalkMap Q.genericPoint).hom ((Y.presheaf.germ U _ hyU).hom s)
    with ht
  have hcomap : IdealSheafData.stalk (P.idealSheaf.comap g) Q.genericPoint = Ideal.span {t} := by
    rw [MMP.stalk_comap_eq_span P.idealSheaf g U hideal hQU,
      ht, Scheme.Hom.germ_stalkMap_apply]
  rw [hcomap]
  change _ = (((Module.length Q.localRing (Q.localRing ⧸ Ideal.span {t})).toNat : ℕ) : ℤ)
  set z := componentGenericPoint X Q.component
  have hZ : g z ∈ (U : Y.Opens) := Q.map_componentGenericPoint_mem g hE'
  have hzP : g z ∉ P.support := by
    intro hmem
    refine hgen Q.component ?_
    rw [DivisorWithCoeffs.mem_supp_iff]
    exact ⟨P, by simp [DivisorWithCoeffs.coeff_apply], hmem⟩
  have hunit : IsUnit ((Y.presheaf.germ U (g z) hZ).hom s) := by
    rw [← Ideal.span_singleton_eq_top, ← hst _ hZ]
    exact P.idealSheaf.stalkIdeal_eq_top_of_notMem_support hzP
  set W := pointComponent (g z)
  have hW : g z ∈ W.1 := mem_pointComponent _
  have hWU : componentGenericPoint Y W ∈ (U : Y.Opens) :=
    ((isGenericPoint_componentGenericPoint Y W).specializes hW).mem_open U.1.isOpen hZ
  have ha : (stalkToRationalFunctions Y hW).hom hunit.unit = (φ : RationalFunctions Y) W := by
    rw [hgerm W hWU, IsUnit.unit_spec]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply ..
  rw [pullbackComponent_eq _ hloc _ hW hunit.unit ha]
  set v := Units.map (g.stalkMap z).hom.toMonoidHom hunit.unit
  have hu : (v : X.presheaf.stalk z) = Q.toComponent.hom t := by
    change (g.stalkMap z).hom ((Y.presheaf.germ U (g z) hZ).hom s) =
      (X.presheaf.stalkSpecializes _).hom
        ((g.stalkMap Q.genericPoint).hom ((Y.presheaf.germ U _ hyU).hom s))
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply ..).symm
  have ht0 : t ≠ 0 := fun h0 => v.ne_zero (by rw [hu, h0, map_zero])
  have h1 := Q.valuation_eq_exp_ordUnit v
  rw [hu, valuation_toComponent_eq_length Q ht0] at h1
  rw [WithZero.exp_injective h1]

end Mori

/-! ### Maximal irreducible subsets -/

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- Every irreducible subset of `C` is contained in a maximal irreducible subset of `C`. -/
theorem exists_maximal_isIrreducible_superset {C T : Set X} (hT : IsIrreducible T)
    (hTC : T ⊆ C) : ∃ Z, Maximal (fun W => IsIrreducible W ∧ W ⊆ C) Z ∧ T ⊆ Z := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty { t : Set X | IsPreirreducible t ∧ t ⊆ C }
    (fun c hc hcc _ =>
      ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ =>
          let ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
          let ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
          Or.casesOn (hcc.total hpc hqc)
            (fun hpq : p ⊆ q =>
              let ⟨x, hxp, hxuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
              ⟨x, Set.mem_sUnion_of_mem hxp hqc, hxuv⟩)
            fun hqp : q ⊆ p =>
            let ⟨x, hxp, hxuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
            ⟨x, Set.mem_sUnion_of_mem hxp hpc, hxuv⟩,
          Set.sUnion_subset fun t ht => (hc ht).2⟩,
        fun _ hxc => Set.subset_sUnion_of_mem hxc⟩)
    T ⟨hT.isPreirreducible, hTC⟩
  refine ⟨m, ⟨⟨⟨hT.nonempty.mono hsm, hm.prop.1⟩, hm.prop.2⟩, fun W hW hmW => ?_⟩, hsm⟩
  exact (hm.eq_of_subset ⟨hW.1.isPreirreducible, hW.2⟩ hmW).symm.subset

/-- A maximal irreducible subset of a closed set is closed. -/
private theorem isClosed_of_maximal_isIrreducible_subset {C Z : Set X} (hC : IsClosed C)
    (hZ : Maximal (fun W => IsIrreducible W ∧ W ⊆ C) Z) : IsClosed Z :=
  closure_subset_iff_isClosed.mp (hZ.2 ⟨hZ.1.1.closure, closure_minimal hZ.1.2 hC⟩ subset_closure)

/-- In a quasi-sober space, every point `w` of a closed set `C` lies on an irreducible component
`Z` of `C`, that is, a maximal irreducible subset of `C`, and `Z` has a generic point. -/
theorem exists_maximal_isIrreducible_isGenericPoint [QuasiSober X] {C : Set X}
    (hC : IsClosed C) {w : X} (hw : w ∈ C) :
    ∃ (Z : Set X) (ζ : X), Maximal (fun T => IsIrreducible T ∧ T ⊆ C) Z ∧
      IsGenericPoint ζ Z ∧ w ∈ Z := by
  obtain ⟨Z, hZ, hwZ⟩ := exists_maximal_isIrreducible_superset isIrreducible_singleton
    (Set.singleton_subset_iff.mpr hw)
  have := hZ.1.1.isGenericPoint_genericPoint_closure
  rw [(isClosed_of_maximal_isIrreducible_subset hC hZ).closure_eq] at this
  exact ⟨Z, _, hZ, this, hwZ rfl⟩

end Topology

/-! ### Morphisms to a fibre product over affine space -/

/-- For a morphism `cc` to the fibre product of `T` and `Z`, the two pull-backs of a global
function on the base of the cospan to the source of `cc` agree. -/
private theorem comp_pullback_snd_appTop {A S₁ S₂ W : Scheme.{u}} (T : S₁ ⟶ A) (Z : S₂ ⟶ A)
    (cc : W ⟶ pullback T Z) (s : Γ(A, ⊤)) :
    (cc ≫ pullback.snd T Z).appTop (Z.appTop s) = (cc ≫ pullback.fst T Z).appTop (T.appTop s) := by
  have := congrArg (fun f : W ⟶ A => f.appTop s)
    (congrArg (cc ≫ ·) (pullback.condition (f := T) (g := Z)))
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    Category.assoc] using this.symm

/-- For a morphism `cc` to the fibre product of `Tm ≫ homOfVector f₀ t` and `homOfVector fV z`
over affine space, the pull-backs of the coordinates `z i` and `Tm^♯ (t i)` agree. -/
theorem comp_pullback_snd_appTop_of_homOfVector {n : Type u} {S A₀ X₁ V W : Scheme.{u}}
    (f₀ : A₀ ⟶ S) (t : n → Γ(A₀, ⊤)) (Tm : X₁ ⟶ A₀) (fV : V ⟶ S) (z : n → Γ(V, ⊤))
    (cc : W ⟶ pullback (Tm ≫ AffineSpace.homOfVector f₀ t) (AffineSpace.homOfVector fV z))
    (i : n) :
    (cc ≫ pullback.snd _ _).appTop (z i) =
      (cc ≫ pullback.fst _ _).appTop (Tm.appTop (t i)) := by
  have h := comp_pullback_snd_appTop _ _ cc (AffineSpace.coord S i)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    AffineSpace.homOfVector_appTop_coord] at h ⊢
  exact h

end MMP
