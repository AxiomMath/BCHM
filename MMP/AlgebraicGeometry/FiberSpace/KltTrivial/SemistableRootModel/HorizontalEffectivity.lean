module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor

/-!
# Horizontal prime divisors and effectivity on a semistable root model

Let `X` and `Y` be normal varieties over a field `k`, let `f : X → Y` be a morphism, let `B` be an
`ℝ`-divisor on `X` and `D` a `ℚ`-divisor on `Y`, let `φ ∈ k(X)^×` and `b ∈ ℕ`, and let `π : X̃ → X`
be the normalization of `X` in `k(X)[t]/(t^b - φ)`. Fix a semistable root model of `f`, `B`, `D`,
`φ` and `b` in the sense of `Flips.IsSemistableRootModel`; among its data are normal projective
varieties `T` and `V` over `k`, a dominant morphism `h : V → T` and a morphism `ρ : V → X̃`. Write
`K_{V/T}` for the relative canonical divisor of `h`. For a non-zero rational function `u ∈ k(V)`
put `D_u = div_V(u) + K_{V/T}`. Then there is a non-empty open `U ⊆ T` such that `D_u` has
non-negative coefficient along every prime divisor of `V` meeting `h⁻¹(U)` if and only if `D_u` has
non-negative coefficient along every prime divisor of `V` horizontal over `T`.

Since `V` and `T` are projective varieties over `k`, `h` is proper, so `h(Q)` is closed for every
prime divisor `Q` of `V`. A horizontal `Q` therefore maps onto `T` and meets `h⁻¹(U)` for every
non-empty open `U`. Conversely, if `D_u` is non-negative along every horizontal prime divisor, the
finitely many prime divisors with negative coefficient in `D_u` are vertical, their images are
proper closed subsets of `T`, which is irreducible, and `U` is the complement of their union.

## Main results

* `Flips.IsSemistableRootModel.exists_coeff_nonneg_iff_forall_isHorizontal`: for a unit `u` of the
  rational functions of `V`, `div_V(u) + K_{V/T}` is non-negative along every prime divisor meeting
  `h⁻¹(U)` for some non-empty open `U ⊆ T` if and only if it is non-negative along every prime
  divisor horizontal over `T`.

## Implementation notes

* `K_{V/T}` is `Flips.relativeCanonicalDivisor` taken with the dominant morphism `ρ ≫ π : V ⟶ X`,
  `div_V(u)` is `Mori.principalDivisor u` for a unit `u` of the rational functions of `V`, and a
  prime divisor `Q` meets `h⁻¹(U)` when `Q.support ∩ h⁻¹(U)` is non-empty. Horizontality is
  `Mori.PrimeDivisor.IsHorizontal h`, so a prime divisor is vertical exactly when it is not
  horizontal.
* Ambro [Ambro2004] works over `ℂ` with a klt-trivial fibration `f`. Here `k` is an arbitrary
  field, `B` is an `ℝ`-divisor, and `f` is not assumed klt-trivial: the only hypothesis on `f`,
  `B`, `D`, `φ` and `b` is the semistable root model `Flips.IsSemistableRootModel`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

private theorem isClosed_support_aux {V : Scheme.{u}} (Q : MMP.Mori.PrimeDivisor V) :
    IsClosed (Q.support : Set V) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact isClosed_closure

private theorem image_support_eq_univ {V T : Scheme.{u}} (h : V ⟶ T) [IsProper h]
    {Q : MMP.Mori.PrimeDivisor V} (hQ : Q.IsHorizontal h) :
    h '' (Q.support : Set V) = Set.univ := by
  have hc : IsClosed (h '' (Q.support : Set V)) := h.isClosedMap _ (isClosed_support_aux Q)
  have hd : Dense (h '' (Q.support : Set V)) := hQ
  rw [← hc.closure_eq]
  exact hd.closure_eq

private theorem exists_open_forall_not_meets {V T : Scheme.{u}} [IrreducibleSpace T]
    (h : V ⟶ T) [IsProper h] (P : MMP.Mori.PrimeDivisor V → Prop) (hfin : {Q | P Q}.Finite)
    (hv : ∀ Q, P Q → ¬ Q.IsHorizontal h) :
    ∃ U : T.Opens, (U : Set T).Nonempty ∧
      ∀ Q : MMP.Mori.PrimeDivisor V, P Q →
        ¬ ((Q.support : Set V) ∩ (h ⁻¹ᵁ U : Set V)).Nonempty := by
  classical
  have hcl : ∀ Q : MMP.Mori.PrimeDivisor V, IsClosed (h '' (Q.support : Set V)) :=
    fun Q => h.isClosedMap _ (isClosed_support_aux Q)
  let Z : Set T := ⋃ Q ∈ hfin.toFinset, h '' (Q.support : Set V)
  have hZc : IsClosed Z := (hfin.toFinset.finite_toSet).isClosed_biUnion fun Q _ => hcl Q
  have hZne : Z ≠ Set.univ := by
    intro hZ
    have hirr : IsIrreducible (Set.univ : Set T) := IrreducibleSpace.isIrreducible_univ T
    rw [isIrreducible_iff_sUnion_isClosed] at hirr
    obtain ⟨z, hz, hsub⟩ := hirr (hfin.toFinset.image fun Q => h '' (Q.support : Set V)) (by
      intro z hz
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hz
      exact hcl Q) (by
      intro t _
      have : t ∈ Z := hZ ▸ Set.mem_univ t
      simp only [Z, Set.mem_iUnion] at this
      obtain ⟨Q, hQ, ht⟩ := this
      refine Set.mem_sUnion.2 ⟨h '' (Q.support : Set V), ?_, ht⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨Q, hQ, rfl⟩)
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hz
    refine hv Q (by simpa using hQ) ?_
    show Dense (h '' (Q.support : Set V))
    rw [Set.eq_univ_of_univ_subset hsub]
    exact dense_univ
  refine ⟨⟨Zᶜ, hZc.isOpen_compl⟩, Set.nonempty_compl.2 hZne, ?_⟩
  rintro Q hQ ⟨x, hxQ, hxU⟩
  apply hxU
  simp only [Z, Set.mem_iUnion]
  exact ⟨Q, by simpa using hQ, x, hxQ, rfl⟩

/-- Let `hM` be a semistable root model of `f : X ⟶ Y` with boundary `B`, `ℚ`-divisor `D`, rational
function `φ` and exponent `b`, whose data include a morphism `h : V ⟶ T`, let `K_{V/T}` be the
relative canonical divisor of `h`, and let `u ∈ k(V)^×`. There is a non-empty open `U ⊆ T` such
that `div_V(u) + K_{V/T}` has non-negative coefficient along every prime divisor of `V` meeting
`h⁻¹(U)` if and only if it has non-negative coefficient along every prime divisor of `V` horizontal
over `T`. -/
@[mmp "lem_msp_eigen_rank_one_horizontal"]
public theorem IsSemistableRootModel.exists_coeff_nonneg_iff_forall_isHorizontal
    {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (u : (RationalFunctions V)ˣ) :
    (∃ U : T.Opens, (U : Set T).Nonempty ∧
      ∀ Q : MMP.Mori.PrimeDivisor V, ((Q.support : Set V) ∩ (h ⁻¹ᵁ U : Set V)).Nonempty →
        0 ≤ (principalDivisor u + relativeCanonicalDivisor sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h).coeff Q) ↔
      ∀ Q : MMP.Mori.PrimeDivisor V, Q.IsHorizontal h →
        0 ≤ (principalDivisor u + relativeCanonicalDivisor sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h).coeff Q := by
  haveI : IsProper h := by
    haveI := hM.isProjectiveVariety_V
    haveI := hM.isProjectiveVariety_T
    have : IsProper (h ≫ sT) :=
      isProper_of_isProjectiveMorphism _ IsProjectiveVariety.isProjective
    exact IsProper.of_comp h sT
  generalize principalDivisor u + relativeCanonicalDivisor sX Ω ωT hωT
          (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
            (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
            X.fromSpecStalk (genericPoint X)).fromNormalization) h = Dx
  constructor
  · rintro ⟨U, ⟨t, ht⟩, hU⟩ Q hQ
    have hmem : t ∈ h '' (Q.support : Set V) := (image_support_eq_univ h hQ).symm ▸ Set.mem_univ t
    obtain ⟨x, hx, hxt⟩ := hmem
    exact hU Q ⟨x, hx, by
      show h x ∈ (U : Set T)
      rw [hxt]; exact ht⟩
  · intro hH
    have hfin : {Q : MMP.Mori.PrimeDivisor V | ¬ 0 ≤ Dx.coeff Q}.Finite := by
      refine (Finset.finite_toSet Dx.support).subset ?_
      intro Q hQ
      simp only [Set.mem_setOf_eq] at hQ
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hQ (by rw [DivisorWithCoeffs.coeff_apply, h0])
    obtain ⟨U, hUne, hU⟩ := exists_open_forall_not_meets h (fun Q => ¬ 0 ≤ Dx.coeff Q) hfin
      (fun Q hQ hh => hQ (hH Q hh))
    exact ⟨U, hUne, fun Q hQ => by_contra fun hneg => hU Q hneg hQ⟩

end MMP.Flips

end
