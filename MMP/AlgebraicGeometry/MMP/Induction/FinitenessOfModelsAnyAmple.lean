module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleMember
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleTransfer
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution

/-!
# Finiteness of models for every effective relatively ample divisor

Let `m` be a natural number, `U` a normal projective variety, `T` a normal variety of dimension
`m`, `π : T ⟶ U` a projective morphism, `V` a rational affine subspace of the `ℝ`-divisors on `T`,
`K` a canonical divisor of `T` such that some pair `(T, Θ₀)` with canonical divisor `K` is Kawamata
log terminal, and `C` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor on `T`. If finiteness of
models holds in dimension `m` (`BCHM.FinitenessOfModels m`), then there are finitely many
birational maps `ψ_j : T ⤏ Z_j` over `U` such that, for every `B ∈ V` with `B ≥ 0`, every weak log
canonical model `φ : T ⤏ Y` of `K + C + B` over `U` is `ξ ∘ ψ_j` for some `j` and some isomorphism
`ξ : Z_j ≅ Y`. By definition, `BCHM.FinitenessOfModels m` asserts finiteness of models only for `C`
a general ample `ℚ`-divisor.

## Main results

* `BCHM.FinitenessOfModels.exists_eq_compHom_of_isRelativelyAmple`: if `BCHM.FinitenessOfModels`
  holds in dimension `m`, then the weak log canonical models of `K + C + B` over `U`, for `B ∈ V`
  with `B ≥ 0`, factor through finitely many birational maps.

## Implementation notes

The setting is that of `BCHM.FinitenessOfModels`: varieties over `ℂ` in `Scheme.{0}`, with
structure morphisms `sT : T ⟶ Spec ℂ` and `sU : U ⟶ Spec ℂ`, the scheme-theoretic properties of `T`
quantified as instances, the dimension of `T` its topological Krull dimension, and `π` a morphism
of varieties, that is, `π ≫ sU = sT`. Log canonicity of the pair `(T, C + B)` is part of
`BCHM.RationalMap.IsWeakLogCanonicalModel`, so it is not a separate hypothesis. The `π`-ampleness
of `C` is `Flips.IsRelativelyAmple` of its image `Mori.QDivisor.toRDivisor C`. The finitely many
maps `ψ_j` are indexed by `Fin l` for some `l : ℕ`, and the composite `ξ ∘ ψ_j` is
`AlgebraicGeometry.Scheme.RationalMap.compHom`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem E and §1, after Definition 1.1.4
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The birational transform of a divisor commutes with regarding it as an `ℝ`-divisor. -/
private theorem transformDivisor_toRDivisor_apply {X Y : Scheme.{0}} (φ : X.RationalMap Y)
    (D : Divisor X) (P : Mori.PrimeDivisor Y) :
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D)) P =
      ((Mori.RationalMap.transformDivisor φ D P : ℤ) : ℝ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp only [map_add, Finsupp.add_apply, h, h', Int.cast_add]
  | single Q r =>
    have e : Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
      simp [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
        DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
    rw [e]
    cases hQ : Mori.RationalMap.transformPrimeDivisor φ Q with
    | none =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_none hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_none hQ]
      simp
    | some E =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_some hQ]
      by_cases h : E = P
      · subst h; simp
      · simp [Finsupp.single_apply, h]

/-- `∼_{ℚ,U}` is symmetric. -/
private theorem qLinearlyEquivalentOver_symm {X U : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π D D') : RDivisor.QLinearlyEquivalentOver π D' D := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  have : D' - D = -(D - D') := by abel
  rw [this, e]
  simp only [neg_smul, Finset.sum_neg_distrib, Rat.cast_neg, neg_add]

/-- If the finiteness of models `FinitenessOfModels` holds in dimension `m`, then for every normal
projective variety `U` over `ℂ`, every projective morphism `π : T ⟶ U` from a normal variety `T` of
dimension `m`, every rational affine subspace `V` of the `ℝ`-divisors on `T`, every klt pair
`(T, Θ₀)` with canonical divisor `K`, and every effective `π`-ample `ℚ`-Cartier `ℚ`-divisor `C`,
there are finitely many birational maps `ψ_j : T ⤏ Z_j` over `U` such that every weak log canonical
model `φ : T ⤏ Y` of `K + C + B` over `U`, with `B ∈ V` and `B ≥ 0`, is `ξ ∘ ψ_j` for some `j` and
some isomorphism `ξ : Z_j ≅ Y`. -/
@[mmp "lem_bsl_e_any_ample"]
public theorem FinitenessOfModels.exists_eq_compHom_of_isRelativelyAmple {m : ℕ}
    (hE : FinitenessOfModels m) {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    [CompactSpace T] [LocallyOfFiniteType sT] (hdim : topologicalKrullDim T = m)
    {π : T ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sT)
    {V : Set (RDivisor T)} (hV : RDivisor.IsRationalAffineSubspace V)
    {K : Divisor T} {Θ₀ : RDivisor T} (hΘ₀ : IsKawamataLogTerminal sT m K Θ₀)
    {C : QDivisor T} (hC₀ : C.IsEffective) (hCq : C.IsQCartier)
    (hCa : IsRelativelyAmple π (QDivisor.toRDivisor C)) :
    ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (πZ : ∀ j, Z j ⟶ U) (ψ : ∀ j, T.RationalMap (Z j)),
      (∀ j, Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
      ∀ B ∈ V, 0 ≤ B →
      ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
        (πY : Y ⟶ U) (φ : T.RationalMap Y), πY ≫ sU = sY →
        RationalMap.IsWeakLogCanonicalModel sT sY π πY m K (QDivisor.toRDivisor C + B) φ →
        ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom := by
  classical
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  haveI : IsNormal U := hUn.2
  have hTn : IsNormalVariety ℂ sT := hΘ₀.1.isNormalVariety
  have h𝒜 := hE U sU hUn hUp T sT hdim π hπ hπU V hV K Θ₀ hΘ₀
  obtain ⟨p, D₀, D, hVeq⟩ := id hV
  let S : Finset (Mori.PrimeDivisor T) :=
    D₀.support ∪ Finset.univ.biUnion (fun i => (D i).support)
  let G : Divisor T := ∑ Q ∈ S, Finsupp.single Q (1 : ℤ)
  have hGc : ∀ P, G.coeff P = if P ∈ S then 1 else 0 := fun P => by
    simp [G, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hGred : MMP.Intersection.IsReducedEffective G := fun P => by
    rw [hGc]; split_ifs <;> simp
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun P => by
    rw [Divisor.coeff_toRDivisor, hGc]; split_ifs <;> norm_num
  obtain ⟨Y₁, f, hres, -⟩ := exists_isLogResolution_isProjectiveMorphism sT hTn
    (Divisor.toRDivisor G) hbd
  have hres' := hres
  obtain ⟨-, -, -, -, hf, G', h01, hiff, hsnc⟩ := hres'
  let t : LogResolutionTriple sT :=
    { Y := Y₁, f := f, sigma := G', G := G, isReducedEffective_G := hGred,
      isLogResolution := hres, isSNCDivisor_sigma := hsnc,
      coeff_sigma_eq_one_of_isExceptional := fun P hP => by
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inr hP)) (by rw [h]; norm_num)
        · exact h
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hP' : (birationalInverseTransform f hf' (Divisor.toRDivisor G)).coeff P ≠ 0 := by
          change (Mori.RationalMap.transformDivisor _ (Divisor.toRDivisor G)) P ≠ 0
          rw [transformDivisor_toRDivisor_apply]
          exact_mod_cast hP
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inl hP')) (by rw [h]; norm_num)
        · exact h }
  obtain ⟨C', hC'𝒜, hC'gen, hC'lin⟩ :=
    ContainsGeneralAmple.exists_mem_isGeneralAmpleDivisor (k := ℂ) h𝒜 hUp hπ hπU
      (J := Unit) (fun _ => t) hCq hCa
  obtain ⟨-, l, Z, πZ, ψ, hψ, hmain⟩ := hC'𝒜
  refine ⟨l, Z, πZ, ψ, hψ, fun B hB hB0 Y sY _ _ πY φ hYU hφ => ?_⟩
  have hBsupp : ∀ P : Mori.PrimeDivisor T, B.coeff P ≠ 0 → (t.G).coeff P ≠ 0 := by
    intro P hP
    rw [hVeq] at hB
    obtain ⟨c, rfl⟩ := hB
    change G.coeff P ≠ 0
    intro hG0
    have hPS' : P ∉ S := fun h => by
      rw [hGc, if_pos h] at hG0
      exact one_ne_zero hG0
    have h0 : D₀ P = 0 := by
      by_contra h; exact hPS' (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h))
    have hi : ∀ i, D i P = 0 := fun i => by
      by_contra h
      exact hPS' (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
    apply hP
    have hq : ∀ Q : QDivisor T, (QDivisor.toRDivisor Q) P = ((Q P : ℚ) : ℝ) := fun Q => rfl
    show (QDivisor.toRDivisor D₀ + ∑ i, c i • QDivisor.toRDivisor (D i)) P = 0
    rw [Finsupp.add_apply, Finsupp.finset_sum_apply]
    simp [hq, h0, hi]
  have hlc : IsLogCanonical sT m K (B + QDivisor.toRDivisor C) := by
    rw [add_comm]; exact hφ.isLogCanonical
  have hφ' : RationalMap.IsWeakLogCanonicalModel sT sY π πY m K
      (B + QDivisor.toRDivisor C) φ := by
    rw [add_comm]; exact hφ
  have hres2 := (IsGeneralAmpleDivisor.isLogCanonical_and_isWeakLogCanonicalModel
    (X := T) hUp hπ hπU (T := fun _ : Unit => t) hC'gen hC₀ hCq
    (qLinearlyEquivalentOver_symm hC'lin) (Θ := B) (fun P => hB0 P) () hBsupp hlc).2 sY πY φ hφ'
  rw [add_comm] at hres2
  exact hmain B hB hB0 Y sY πY φ hYU hres2

end MMP.BCHM
