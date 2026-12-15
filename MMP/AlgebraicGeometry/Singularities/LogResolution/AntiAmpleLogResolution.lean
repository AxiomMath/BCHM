module
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleOverResolution
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.Subtraction
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalAntiampleDivisor
public import MMP.AlgebraicGeometry.Divisor.DominantCartierPullbackSheaf
public import MMP.AlgebraicGeometry.MMP.Fourfold.AffineBaseRegularGeneration

/-!
# Log resolutions with an anti-ample exceptional divisor

Let `X` be a normal quasi-projective variety over `ℂ`, let `Δ` be an `ℝ`-divisor on `X`, and let
`Supp Δ` be the reduced support of `Δ`. Then `(X, Supp Δ)` has a projective log resolution
`g : Y ⟶ X` together with an effective Cartier divisor `F` on `Y`, all of whose components are
`g`-exceptional, such that `-F` is `g`-ample.

## Main results

* `Flips.exists_isLogResolution_isRelativelyAmpleCartier_neg`: for a normal quasi-projective
  variety `X` over `ℂ` and an `ℝ`-divisor `Δ` on `X`, the pair `(X, Supp Δ)` has a projective log
  resolution `g : Y ⟶ X` and an effective Cartier divisor `F` on `Y`, all of whose components are
  `g`-exceptional, such that `-F` is `g`-ample.

## Implementation notes

`Supp Δ` is the reduced divisor `Intersection.reducedDivisor Δ`, the sum of the prime divisors with
nonzero coefficient in `Δ`, viewed as an `ℝ`-divisor. `Supp Δ` is a boundary, so `(X, Supp Δ)` is a
log variety (`Flips.IsLogVariety`). For a log resolution `g : Y ⟶ X` of `(X, Supp Δ)`, smoothness
of `Y`, the variety structure of `Y` over `ℂ` and birationality and properness of `g` are clauses
of `Flips.IsLogResolution`, and projectivity of `g` is stated separately. For a divisor `F` on
`Y`, a prime divisor `P` of `Y` is a component of `F` when the coefficient of `F` along `P` is
nonzero, and `P` is `g`-exceptional (`Flips.IsExceptionalPrimeDivisor`) when
`dim g(P) ≤ dim X - 2`. For a morphism `f : V ⟶ Z` and a divisor `L` on `V`, the predicate
`Flips.IsRelativelyAmpleCartier f L` requires `V` to be locally Noetherian, normal and
quasi-compact. A smooth variety is locally Noetherian, normal and quasi-compact, and
`Flips.exists_isLogResolution_isRelativelyAmpleCartier_neg` asserts `IsLocallyNoetherian Y`,
`IsNormal Y` and `CompactSpace Y` alongside the existence of `F`.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section LogResolutionAux

open TopologicalSpace MMP.Resolution

/-! ### Prime divisors and generic points -/

private theorem genericPoint_mem_support {X : Scheme.{0}} (P : MMP.Mori.PrimeDivisor X) :
    P.genericPoint ∈ (P.support : Set X) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- The support of a prime divisor, as an irreducible closed subset. -/
private noncomputable def primeIrr {X : Scheme.{0}} (E : AlgebraicGeometry.PrimeDivisor X) :
    IrreducibleCloseds X :=
  IrreducibleCloseds.closureSingleton E.genericPoint

private theorem coe_primeIrr {X : Scheme.{0}} (E : AlgebraicGeometry.PrimeDivisor X) :
    (primeIrr E : Set X) = E.support := by
  rw [E.support_eq_closure]
  rfl

/-- On an irreducible noetherian scheme, only finitely many prime divisors lie in a closed subset
`T ≠ X`: each of them is an irreducible component of `T`. -/
private theorem finite_setOf_support_subset {X : Scheme.{0}} [IrreducibleSpace X]
    [NoetherianSpace X] {T : Set X} (hT : IsClosed T) (hTne : T ≠ Set.univ) :
    {P : MMP.Mori.PrimeDivisor X | (P.support : Set X) ⊆ T}.Finite := by
  refine ((Aux.finite_and_cover_componentsOf hT).1.preimage
    (f := fun P : MMP.Mori.PrimeDivisor X => (P.support : Set X))
    fun P _ Q _ hPQ =>
      MMP.Fourfold.SNCWeight.PrimeDivisorUnion.eq_of_support_subset hPQ.subset).subset ?_
  intro P hP
  refine ⟨⟨MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isIrreducible_support P, hP⟩,
    fun W' hW' hPW' => ?_⟩
  let Wc : IrreducibleCloseds X := ⟨closure W', hW'.1.closure, isClosed_closure⟩
  have hWcT : (Wc : Set X) ⊆ T := closure_minimal hW'.2 hT
  have hle : primeIrr P ≤ Wc := fun x hx => by
    change x ∈ (primeIrr P : Set X) at hx
    rw [coe_primeIrr] at hx
    exact subset_closure (hPW' hx)
  rcases eq_or_lt_of_le hle with heq | hlt
  · intro x hx
    change x ∈ (P.support : Set X)
    rw [← coe_primeIrr, heq]
    exact subset_closure hx
  · exfalso
    have h1 : Order.coheight (primeIrr P) = 1 := by
      rw [← codimension_eq_coheight]
      exact P.codimension_one
    have h := Order.coheight_add_one_le hlt
    rw [h1] at h
    have hmax : IsMax Wc := Order.coheight_eq_zero.mp (nonpos_iff_eq_zero.mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (by simpa using h)))
    let Wu : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X,
      isClosed_univ⟩
    have hWu : Wu ≤ Wc := hmax (fun x _ => Set.mem_univ x)
    exact hTne (Set.eq_univ_of_univ_subset ((show (Set.univ : Set X) ⊆ Wc from hWu).trans hWcT))

/-! ### Snc divisors -/

private theorem coeff_sum_single {X : Scheme.{0}} (s : Finset (MMP.Mori.PrimeDivisor X))
    (P : MMP.Mori.PrimeDivisor X) [Decidable (P ∈ s)] :
    (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor X).coeff P = if P ∈ s then 1 else 0 := by
  classical
  simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]

private theorem coeff_sum_single_eq_zero_or_eq_one {X : Scheme.{0}}
    (s : Finset (MMP.Mori.PrimeDivisor X)) (P : MMP.Mori.PrimeDivisor X) :
    (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor X).coeff P = 0 ∨
      (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor X).coeff P = 1 := by
  classical
  rw [coeff_sum_single]
  split_ifs <;> simp

private theorem isSNCDivisor_sum_single {k : Type} [Field k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} (s : Finset (MMP.Mori.PrimeDivisor Y))
    (h : (∑ P ∈ s, Finsupp.single P (1 : ℤ) : Divisor Y).IsSNC sY) :
    MMP.Flips.IsSNCDivisor sY (∑ P ∈ s, Finsupp.single P (1 : ℤ)) :=
  ⟨coeff_sum_single_eq_zero_or_eq_one s, h.1, fun p _ => h.2 p⟩

/-- **A reduced divisor whose components lie in an snc divisor is snc.** -/
private theorem exists_isSNCDivisor_of_isSNCSubset {k : Type} [Field k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} [LocallyOfFinitePresentation sY] (hsm : IsSmoothScheme sY)
    {S : Closeds Y} (hS : IsSNCSubset sY S)
    (Q : MMP.Mori.PrimeDivisor Y → Prop) (hQ : ∀ P, Q P → (P.support : Set Y) ⊆ S) :
    ∃ G : Divisor Y, (∀ P, G.coeff P = 0 ∨ G.coeff P = 1) ∧ (∀ P, G.coeff P = 1 ↔ Q P) ∧
      MMP.Flips.IsSNCDivisor sY G := by
  classical
  rcases hS with rfl | ⟨s, hs, hsnc⟩
  · have hQ0 : ∀ P, ¬ Q P := fun P hP => hQ P hP (genericPoint_mem_support P)
    refine ⟨∑ P ∈ (∅ : Finset (MMP.Mori.PrimeDivisor Y)), Finsupp.single P (1 : ℤ),
      coeff_sum_single_eq_zero_or_eq_one _, fun P => ?_, isSNCDivisor_sum_single _ ?_⟩
    · rw [coeff_sum_single]
      simp [hQ0 P]
    · rw [Finset.sum_empty]
      exact DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme sY hsm
  · have hmem : ∀ P, Q P → P ∈ s := fun P hP => by
      obtain ⟨E, hE, hEP⟩ := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.exists_subset_of_isIrreducible
        (s := s) (A := fun E : MMP.Mori.PrimeDivisor Y => (E.support : Set Y))
        (fun E _ => MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isClosed_support E)
        (MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isIrreducible_support P)
        (by rw [hs]; exact hQ P hP)
      rw [MMP.Fourfold.SNCWeight.PrimeDivisorUnion.eq_of_support_subset hEP]
      exact hE
    refine ⟨∑ P ∈ s.filter Q, Finsupp.single P (1 : ℤ),
      coeff_sum_single_eq_zero_or_eq_one _, fun P => ?_, isSNCDivisor_sum_single _ ?_⟩
    · rw [coeff_sum_single]
      by_cases hP : Q P
      · simp [hP, hmem P hP]
      · simp [hP]
    · refine hsnc.of_support_subset ?_
      intro E hE
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply] at hE ⊢
      simp only [Finsupp.single_apply] at hE ⊢
      rw [Finset.sum_ite_eq'] at hE ⊢
      split_ifs at hE with h1
      · rw [if_pos (Finset.mem_filter.mp h1).1]
        exact one_ne_zero
      · exact absurd rfl hE

/-- A member of an snc family with irreducible support is a prime divisor. -/
private theorem exists_primeDivisor_of_isSNCFamily {k : Type} [Field k] {X : Scheme.{0}}
    {s : X ⟶ Spec (.of k)} {ι : Type*} {F : ι → X.IdealSheafData} (hF : IsSNCFamily s F)
    (i : ι) (hirr : IsIrreducible ((F i).support : Set X)) :
    ∃ P : MMP.Mori.PrimeDivisor X, P.idealSheaf = F i := by
  have hint := isIntegral_subscheme_of_isIrreducible s (F i) (hF.1 i).2.2 hirr
  refine ⟨⟨F i, hint, ?_⟩, rfl⟩
  have hcl := closure_subschemeι_genericPoint (F i)
  refine (hF.1 i).2.1 _ ⟨show closure _ ⊆ _ from hcl.le, fun V hV _ => ?_⟩
  exact show (V : Set X) ⊆ closure _ from hcl ▸ hV

/-- A divisor whose components are members of an snc family is snc. -/
private theorem isSNC_of_isSNCFamily {k : Type} [Field k] {X : Scheme.{0}}
    {s : X ⟶ Spec (.of k)} {ι : Type*} {F : ι → X.IdealSheafData} (hF : IsSNCFamily s F)
    (D : MMP.Mori.DivisorWithCoeffs ℤ X) (hD : ∀ P ∈ D.support, ∃ i, F i = P.idealSheaf) :
    MMP.Mori.DivisorWithCoeffs.IsSNC s D := by
  choose g hg using hD
  refine ⟨fun P hP => ?_, fun x => ?_⟩
  · rw [← hg P hP]
    exact (hF.1 _).2.2
  · obtain ⟨n, w, c, hw, hc, hinj⟩ := hF.2 x
    have hmem : ∀ P : {P : MMP.Mori.PrimeDivisor X // P ∈ D.support ∧ x ∈ P.support},
        x ∈ (F (g P.1 P.2.1)).support := fun P => by
      rw [hg]
      exact P.2.2
    refine ⟨n, w, fun P => c ⟨_, hmem P⟩, hw, fun P Q hPQ => ?_, fun P => ?_⟩
    · have h : g P.1 P.2.1 = g Q.1 Q.2.1 := congrArg Subtype.val (hinj hPQ)
      have : P.1.idealSheaf = Q.1.idealSheaf := by
        rw [← hg P.1 P.2.1, ← hg Q.1 Q.2.1, h]
      exact Subtype.ext (MMP.Mori.PrimeDivisor.ext_idealSheaf this)
    · have := hc ⟨_, hmem P⟩
      rwa [hg] at this

/-- Let `S` be a closed subset of a Noetherian scheme `X` over `k` which is empty, or of pure
codimension one with finitely many irreducible components whose sum, each with its reduced
structure, is a simple normal crossing divisor. Then `S` is empty or the union of finitely many
prime divisors `S₁, …, S_r` such that `S₁ + ⋯ + S_r` is an snc divisor. -/
private theorem isSNCSubset_of_isSNCClosedSubset {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [NoetherianSpace X] {S : Closeds X}
    (hS : IsSNCClosedSubset sX (S : Set X)) : IsSNCSubset sX S := by
  classical
  obtain ⟨-, h | ⟨-, hfin, hfam⟩⟩ := hS
  · exact Or.inl (Closeds.ext (by rw [h]; rfl))
  · right
    have : Fintype (componentsOf (S : Set X)) := hfin.fintype
    have hP : ∀ W : componentsOf (S : Set X), ∃ P : MMP.Mori.PrimeDivisor X,
        P.idealSheaf = componentsFamily (S : Set X) W := fun W =>
      exists_primeDivisor_of_isSNCFamily hfam W (by
        rw [coe_support_componentsFamily S.isClosed W]; exact W.2.1.1)
    choose P hP using hP
    have hPs : ∀ W, (P W).support = (W : Set X) := fun W => by
      change ((P W).idealSheaf.support : Set X) = _
      rw [hP, coe_support_componentsFamily S.isClosed W]
    refine ⟨Finset.univ.image P, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.iUnion_exists,
          Set.iUnion_iUnion_eq', Set.iUnion_subset_iff]
        intro W
        rw [hPs]
        exact W.2.1.2
      · intro x hx
        obtain ⟨-, hcov⟩ := Aux.finite_and_cover_componentsOf S.isClosed
        obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.1 (hcov hx)
        refine Set.mem_biUnion (x := P ⟨W, hW⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
        rw [hPs]
        exact hxW
    · refine isSNC_of_isSNCFamily hfam _ fun Q hQ => ?_
      obtain ⟨E, hE, hQE⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hQ)
      have hQ' : Q = E := Finset.mem_singleton.1 (Finsupp.support_single_subset hQE)
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hE
      exact ⟨W, by rw [hQ', hP]⟩

/-! ### Strict transforms and exceptional divisors -/

private theorem exists_apply_ne_zero_of_mapPrimeDivisors_apply_ne_zero {X Y : Scheme.{0}}
    {R : Type*} [AddCommMonoid R]
    {φ : MMP.Mori.PrimeDivisor X → Option (MMP.Mori.PrimeDivisor Y)}
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : DivisorWithCoeffs.mapPrimeDivisors φ D P ≠ 0) : ∃ Q, D Q ≠ 0 ∧ φ Q = some P := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [Finsupp.sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun Q hQ => ?_
  rw [DivisorWithCoeffs.mapPrimeDivisors_single]
  rcases hφ : φ Q with _ | E
  · rfl
  · have hne' : E ≠ P := fun he => hne Q (Finsupp.mem_support_iff.mp hQ) (by rw [hφ, he])
    exact Finsupp.single_eq_of_ne' hne'

private theorem source_ι_comp_eq_of_toRationalMap_eq {X Y : Scheme.{0}} [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) : e.source.ι ≫ f = e.iso.hom ≫ e.target.ι :=
  ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp he)).symm

private theorem apply_hom_eq_of_isInverse {X Y : Scheme.{0}} [IsReduced Y] [IsReduced X]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = e.symm.toRationalMap) {x : X} (hx : x ∈ g'.domain) :
    f (g'.hom ⟨x, hx⟩) = x := by
  have h1 : (g'.compHom f).toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg', ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.PartialMap.toRationalMap_eq_iff,
      Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
    change e.iso.inv ≫ e.source.ι ≫ f = e.target.ι ≫ 𝟙 X
    rw [source_ι_comp_eq_of_toRationalMap_eq f e he, Iso.inv_hom_id_assoc, Category.comp_id]
  have h2 := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq
    (g := g'.compHom f) (g' := Scheme.PartialMap.id X) h1 hx trivial
  change (g'.hom ≫ f) ⟨x, hx⟩ = (X.topIso.hom ≫ 𝟙 X) ⟨x, trivial⟩ at h2
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans (h2.trans ?_)
  rw [Category.comp_id, Scheme.topIso_hom]
  rfl

private theorem genericPoint_eq_of_transformPrimeDivisor_inverse_eq_some {X Y : Scheme.{0}}
    [IsReduced X] [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {f : Y ⟶ X}
    (hf : IsBirationalMorphism f) {P : MMP.Mori.PrimeDivisor X} {E : MMP.Mori.PrimeDivisor Y}
    (h : MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hf) P = some E) :
    f E.genericPoint = P.genericPoint := by
  obtain ⟨e, he, he'⟩ := hf.isInverse_inverse
  obtain ⟨g', hP, hg'⟩ := MMP.Mori.RationalMap.definedAt_iff.mp
    (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h).1
  rw [genericPoint_eq_of_transformPrimeDivisor_eq_some h g' hg' hP]
  exact apply_hom_eq_of_isInverse f e he g' (hg'.trans he'.symm) hP

private theorem isSeparated_toTerminal_of_isSeparated {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsSeparated sX] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

/-- A component `P` of the strict transform `g⁻¹_* D` under a birational morphism of varieties
lies over a component `Q` of `D`: `g(η_P) = η_Q`. -/
private theorem exists_map_genericPoint_eq_of_birationalInverseTransform_ne_zero
    {k : Type} [Field k] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsVariety k sX) {g : Y ⟶ X} (hY : MMP.Mori.IsVariety k (g ≫ sX))
    (hg : IsBirationalMorphism g) {R : Type*} [AddCommMonoid R] {D : DivisorWithCoeffs R X}
    {P : MMP.Mori.PrimeDivisor Y} (h : MMP.Flips.birationalInverseTransform g hg D P ≠ 0) :
    ∃ Q, D Q ≠ 0 ∧ g P.genericPoint = Q.genericPoint := by
  have : IsIntegral X := hX.toIsIntegral
  have : IsIntegral Y := hY.toIsIntegral
  have : IsSeparated sX := hX.toIsSeparated
  have : IsSeparated (g ≫ sX) := hY.toIsSeparated
  have := isSeparated_toTerminal_of_isSeparated sX
  have := isSeparated_toTerminal_of_isSeparated (g ≫ sX)
  obtain ⟨Q, hQ, hQP⟩ := exists_apply_ne_zero_of_mapPrimeDivisors_apply_ne_zero
    (φ := MMP.Mori.RationalMap.transformPrimeDivisor
      (MMP.Mori.RationalMap.IsBirational.inverse hg)) h
  exact ⟨Q, hQ, genericPoint_eq_of_transformPrimeDivisor_inverse_eq_some hg hQP⟩

private theorem withBot_add_two_le_iff {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n) :
    d + 2 ≤ n ↔ 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_injective h) (by simp)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top => exact absurd (WithBot.coe_injective h) (by simp)
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = ((d + 2 : ℕ) : WithBot ℕ∞) by norm_cast]
        norm_cast
        omega

/-- A variety has finite dimension. -/
private theorem exists_topologicalKrullDim_eq {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX) :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  have : IsIntegral X := hX.toIsIntegral
  have : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  have : QuasiCompact sX := hX.toQuasiCompact
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  have h2 : topologicalKrullDim X ≠ ⊥ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have : Nonempty (IrreducibleCloseds X) := ⟨IrreducibleCloseds.closureSingleton x⟩
    unfold topologicalKrullDim
    rw [Ne, Order.krullDim_eq_bot_iff]
    exact not_isEmpty_of_nonempty _
  generalize topologicalKrullDim X = d at h1 h2
  induction d using WithBot.recBotCoe with
  | bot => exact absurd rfl h2
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd rfl h1
    | coe n => exact ⟨n, rfl⟩

/-- If a prime divisor `P` of `Y` is exceptional over `X`, the image of its generic point has
coheight at least two. -/
private theorem two_le_coheight_of_isExceptionalPrimeDivisor {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{0}} {f : Y ⟶ X} {P : MMP.Mori.PrimeDivisor Y}
    (h : MMP.Flips.IsExceptionalPrimeDivisor sX f P) :
    2 ≤ Order.coheight (f P.genericPoint) := by
  obtain ⟨hY, hf, hp, hexc⟩ := h
  set D := MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY, hf, P⟩ hp
  unfold MMP.Flips.ProperDivisorOver.IsExceptional at hexc
  rw [D.center_eq_toDivisorOver_center, D.toDivisorOver.center_eq_closure_genericPoint,
    hn] at hexc
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX (f P.genericPoint)
  rw [hn] at h
  exact (withBot_add_two_le_iff h).mp hexc

/-- A prime divisor `P` of `Z` whose image has coheight at least two is exceptional. -/
private theorem isExceptionalPrimeDivisor_of_two_le_coheight {k : Type} [Field k]
    {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY) (h : Z ⟶ Y)
    (hZ : IsNormalVariety k (h ≫ sY)) [IsProper h] (hhb : IsBirationalMorphism h)
    (P : MMP.Mori.PrimeDivisor Z) (h2 : 2 ≤ Order.coheight (h P.genericPoint)) :
    MMP.Flips.IsExceptionalPrimeDivisor sY h P := by
  have : IsIntegral Y := hY.1.toIsIntegral
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  obtain ⟨n, hYdim⟩ := exists_topologicalKrullDim_eq hY.1
  refine ⟨hZ, hhb, inferInstance, ?_⟩
  unfold MMP.Flips.ProperDivisorOver.IsExceptional
  rw [MMP.Flips.ProperDivisorOver.center_eq_toDivisorOver_center,
    DivisorOver.center_eq_closure_genericPoint, hYdim]
  have hd := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY (h P.genericPoint)
  rw [hYdim] at hd
  exact (withBot_add_two_le_iff hd).mpr h2

/-- A prime divisor `P` of `Y` exceptional over `X` has its generic point in `Ex(f)`: over the
biregular locus of `f` the generic point of `P` goes to a point of coheight one. -/
private theorem genericPoint_mem_exceptionalSet {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{0}} {f : Y ⟶ X} {P : MMP.Mori.PrimeDivisor Y}
    (h : MMP.Flips.IsExceptionalPrimeDivisor sX f P) :
    P.genericPoint ∈ (MMP.Mori.exceptionalSet f : Set Y) := by
  have h2 := two_le_coheight_of_isExceptionalPrimeDivisor hn h
  by_contra hmem
  have hV : f P.genericPoint ∈ biregularLocus f := by
    by_contra hV
    exact hmem (mem_exceptionalSet.mpr hV)
  rw [MMP.Positivity.coheight_map_of_mem_biregularLocus f hV, P.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-! ### Birational morphisms -/

/-- A composite of birational morphisms of irreducible schemes is birational. -/
private theorem isBirationalMorphism_comp {V X' X : Scheme.{0}} [IrreducibleSpace V]
    [IrreducibleSpace X'] [IrreducibleSpace X] {g : V ⟶ X'} {μ : X' ⟶ X}
    (hg : IsBirationalMorphism g) (hμ : IsBirationalMorphism μ) :
    IsBirationalMorphism (g ≫ μ) := by
  have : Nonempty V := (IrreducibleSpace.isIrreducible_univ V).nonempty.to_subtype.map Subtype.val
  have : Nonempty X' :=
    (IrreducibleSpace.isIrreducible_univ X').nonempty.to_subtype.map Subtype.val
  obtain ⟨Wg, hWgne, hWg⟩ := IsBirationalMorphism.exists_isOpenImmersion hg
  obtain ⟨Wμ, hWμne, hWμ⟩ := IsBirationalMorphism.exists_isOpenImmersion hμ
  obtain ⟨x₀, hx₀⟩ := hWgne
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := nonempty_preirreducible_inter
    (Wg.ι ≫ g).isOpenEmbedding.isOpen_range Wμ.isOpen ⟨_, (⟨x₀, hx₀⟩ : Wg.toScheme), rfl⟩ hWμne
  let U : V.Opens := Wg ⊓ g ⁻¹ᵁ Wμ
  have hwU : w.1 ∈ U := ⟨w.2, hy⟩
  have h1 : IsOpenImmersion (U.ι ≫ g) := by
    rw [← Scheme.homOfLE_ι V (inf_le_left : U ≤ Wg), Category.assoc]
    infer_instance
  have hrange : Set.range (U.ι ≫ g) ⊆ Set.range Wμ.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2.2
  have hfac := IsOpenImmersion.lift_fac Wμ.ι (U.ι ≫ g) hrange
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange ≫ Wμ.ι) := by
    rw [hfac]
    exact h1
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange) :=
    IsOpenImmersion.of_comp _ Wμ.ι
  have hU : IsOpenImmersion (U.ι ≫ g ≫ μ) := by
    rw [← Category.assoc, ← hfac, Category.assoc]
    infer_instance
  let V' : X.Opens := (U.ι ≫ g ≫ μ).opensRange
  have hle : U ≤ (g ≫ μ) ⁻¹ᵁ V' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (g ≫ μ) U V' ⟨_, hwU⟩
    ⟨_, ⟨⟨w.1, hwU⟩, rfl⟩⟩ hle ?_
  have e : (g ≫ μ).resLE V' U hle = (U.ι ≫ g ≫ μ).isoOpensRange.hom := by
    rw [← cancel_mono V'.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.isoOpensRange_hom_ι]
  rw [e]
  infer_instance

/-- A proper birational morphism onto a normal variety is biregular at the generic point. -/
private theorem genericPoint_mem_biregularLocus {k : Type} [Field k] {X Y : Scheme.{0}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (f : Y ⟶ X)
    (hY : MMP.Mori.IsVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f) :
    genericPoint X ∈ biregularLocus f := by
  haveI : IsNormal X := hX.2
  haveI := hX.1
  haveI := hY
  have h := two_le_closedsCodimension_compl_biregularLocus sX f hf
  by_contra hη
  have h2 := (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp h) (genericPoint X) hη
  have h0 : Order.coheight (genericPoint X) = 0 := Order.coheight_eq_zero.mpr fun y _ =>
    (Scheme.le_iff_specializes).mpr ((genericPoint_spec X).specializes (Set.mem_univ y))
  rw [h0] at h2
  exact absurd h2 (by decide)

/-! ### Finite sets of prime divisors -/

private theorem isClosed_sup_support {Y : Scheme.{0}} (D : Finset (MMP.Mori.PrimeDivisor Y)) :
    IsClosed (D.sup fun E => (E.idealSheaf.support : Set Y)) := by
  rw [Finset.sup_set_eq_biUnion]
  exact isClosed_biUnion_finset fun E _ => E.idealSheaf.support.isClosed

/-- Every point of coheight one of a closed `T` lies on a prime divisor contained in `T`. -/
private theorem mem_sup_support_of_coheight_eq_one {Y : Scheme.{0}} {T : Set Y}
    (hTc : IsClosed T) (hT : {P : MMP.Mori.PrimeDivisor Y | (P.support : Set Y) ⊆ T}.Finite)
    {y : Y} (hy : Order.coheight y = 1) (hyT : y ∈ T) :
    y ∈ hT.toFinset.sup fun E => (E.idealSheaf.support : Set Y) := by
  set Q := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hy
  have hQ : (Q.support : Set Y) = closure {y} := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
  rw [Finset.sup_set_eq_biUnion]
  refine Set.mem_iUnion₂.mpr ⟨Q, ?_, show y ∈ (Q.support : Set Y) from hQ ▸ subset_closure rfl⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hQ]
  exact closure_minimal (Set.singleton_subset_iff.mpr hyT) hTc

/-- A prime divisor whose generic point lies in a closed set is contained in it. -/
private theorem support_subset_of_genericPoint_mem {Y : Scheme.{0}} (S : Closeds Y)
    {Q : MMP.Mori.PrimeDivisor Y} (hQ : Q.genericPoint ∈ (S : Set Y)) :
    (Q.support : Set Y) ⊆ S := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact closure_minimal (Set.singleton_subset_iff.mpr hQ) S.isClosed

/-- The generic point of a prime divisor off `Ex(g)` maps to a point of coheight one. -/
private theorem coheight_map_genericPoint_of_notMem_exceptionalSet {Y Y₁ : Scheme.{0}}
    (g : Y ⟶ Y₁) {Q : MMP.Mori.PrimeDivisor Y}
    (hQ : Q.genericPoint ∉ (Mori.exceptionalSet g : Set Y)) :
    Order.coheight (g Q.genericPoint) = 1 := by
  have hb : g Q.genericPoint ∈ biregularLocus g := by
    by_contra hb
    exact hQ (mem_exceptionalSet.mpr hb)
  rw [MMP.Positivity.coheight_map_of_mem_biregularLocus g hb, Q.coheight_genericPoint]

/-- The generic point of a proper birational model of a normal variety lies neither over the
support of a divisor nor in the exceptional set. -/
private theorem genericPoint_notMem_of_isBirationalMorphism {k : Type} [Field k]
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (Δ : RDivisor X)
    [IsIntegral Y] (P : Y ⟶ X) [IsProper P] (hY : MMP.Mori.IsVariety k (P ≫ sX))
    (hP : IsBirationalMorphism P) :
    P (genericPoint Y) ∉ (Δ.supp : Set X) ∧
      genericPoint Y ∉ (Mori.exceptionalSet P : Set Y) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsDominant P := hP.isDominant
  have hη := MMP.Positivity.map_genericPoint_eq_of_isDominant P
  exact ⟨fun h => MMP.Fourfold.genericPoint_notMem_supp Δ (hη ▸ h),
    fun h => mem_exceptionalSet.mp h (hη ▸ genericPoint_mem_biregularLocus hX _ hY hP)⟩

/-! ### Log resolutions -/

/-- **A resolution which is snc along `Ex(g) ∪ g⁻¹(Supp D)` gives a log resolution.** Let
`P : Y₁ ⟶ X` be a proper birational morphism from a variety onto a normal variety `X` with a
boundary `B`, and `D` a finite set of prime divisors of `Y₁` through every point of coheight one
lying over `Supp B` or in `Ex(P)`. If `g : Y ⟶ Y₁` is a resolution with `Ex(g) ∪ g⁻¹(Supp D)` an
snc divisor, then `g ≫ P` is a log resolution of `(X, B)`. -/
private theorem isLogResolution_comp {k : Type} [Field k] {X Y₁ Y : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) (hX : IsNormalVariety k sX) (B : RDivisor X)
    (hB : MMP.Flips.IsBoundary B) (P : Y₁ ⟶ X) [IsProper P] (hP : IsBirationalMorphism P)
    (sY₁ : Y₁ ⟶ Spec (.of k)) (hs : P ≫ sX = sY₁) (hY₁ : MMP.Mori.IsVariety k sY₁)
    (D : Finset (MMP.Mori.PrimeDivisor Y₁))
    (hD : ∀ y : Y₁, Order.coheight y = 1 →
      (P y ∈ (B.supp : Set X) ∨ y ∈ (Mori.exceptionalSet P : Set Y₁)) →
        y ∈ (D.sup fun E => (E.idealSheaf.support : Set Y₁)))
    (g : Y ⟶ Y₁) [IsProper g] (hg : IsResolutionOfVariety sY₁ g)
    (hsnc : IsSNCClosedSubset (g ≫ sY₁)
      ((Mori.exceptionalSet g : Set Y) ∪ g ⁻¹' (D.sup fun E => (E.idealSheaf.support : Set Y₁)))) :
    MMP.Flips.IsLogResolution sX B (g ≫ P) := by
  classical
  subst hs
  obtain ⟨hXv, hXn⟩ := hX
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  have hYv : MMP.Mori.IsVariety k ((g ≫ P) ≫ sX) := by simpa using hg.isVariety_source
  have hYsm : IsSmoothScheme ((g ≫ P) ≫ sX) := by simpa using hg.isSmoothScheme
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsIntegral Y₁ := hY₁.toIsIntegral
  haveI : LocallyOfFiniteType ((g ≫ P) ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation ((g ≫ P) ≫ sX) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := (g ≫ P) ≫ sX)).mpr inferInstance
  haveI : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType ((g ≫ P) ≫ sX)
  have hgP : IsBirationalMorphism (g ≫ P) := isBirationalMorphism_comp hg.isBirationalMorphism hP
  set SD : Set Y₁ := D.sup fun E => (E.idealSheaf.support : Set Y₁)
  have hSDc : IsClosed SD := isClosed_sup_support D
  set S : Closeds Y := Mori.exceptionalSet g ⊔ ⟨g ⁻¹' SD, hSDc.preimage g.continuous⟩ with hSdef
  have hSsnc : IsSNCSubset ((g ≫ P) ≫ sX) S :=
    isSNCSubset_of_isSNCClosedSubset (Category.assoc g P sX ▸ hsnc)
  obtain ⟨n₀, hn₀⟩ := exists_topologicalKrullDim_eq hXv
  have key : ∀ Q : MMP.Mori.PrimeDivisor Y,
      (P (g Q.genericPoint) ∈ (B.supp : Set X) ∨
        g Q.genericPoint ∈ (Mori.exceptionalSet P : Set Y₁)) → Q.genericPoint ∈ (S : Set Y) := by
    intro Q hQ
    by_cases hQg : Q.genericPoint ∈ (Mori.exceptionalSet g : Set Y)
    · exact Or.inl hQg
    · exact Or.inr (hD _ (coheight_map_genericPoint_of_notMem_exceptionalSet g hQg) hQ)
  set Z : Closeds Y₁ := (biregularLocus g).compl
  have hπ : IsIso (g ∣_ ⟨(Z : Set Y₁)ᶜ, Z.isClosed.isOpen_compl⟩) := by
    rw [show (⟨(Z : Set Y₁)ᶜ, Z.isClosed.isOpen_compl⟩ : Y₁.Opens) = biregularLocus g from
      TopologicalSpace.Opens.ext (compl_compl _)]
    exact isBiregular_biregularLocus g
  have hQ : ∀ Q : MMP.Mori.PrimeDivisor Y,
      ((MMP.Flips.birationalInverseTransform (g ≫ P) hgP B).coeff Q ≠ 0 ∨
        MMP.Flips.IsExceptionalPrimeDivisor sX (g ≫ P) Q) → (Q.support : Set Y) ⊆ S := by
    rintro Q (h | h)
    · obtain ⟨R, hR, hgR⟩ :=
        exists_map_genericPoint_eq_of_birationalInverseTransform_ne_zero hXv hYv hgP h
      refine support_subset_of_genericPoint_mem S (key Q (Or.inl ?_))
      rw [← Scheme.Hom.comp_apply, hgR]
      exact DivisorWithCoeffs.support_subset_supp hR (genericPoint_mem_support R)
    · have hEx := genericPoint_mem_exceptionalSet hn₀ h
      rcases MMP.Fourfold.SNCWeight.SNCModel.exceptionalSet_comp_subset P g Z hπ
        (B := (Z : Set Y₁) ∪ (Mori.exceptionalSet P : Set Y₁)) Set.subset_union_right
        Set.subset_union_left hEx with h1 | h2
      · exact support_subset_of_genericPoint_mem S (Or.inl (mem_exceptionalSet.mpr h1))
      · exact support_subset_of_genericPoint_mem S (key Q (Or.inr h2))
  obtain ⟨G, hG01, hGiff, hGsnc⟩ := exists_isSNCDivisor_of_isSNCSubset hYsm hSsnc _ hQ
  exact ⟨⟨⟨hXv, hXn⟩, hB⟩, hYv, hYsm, inferInstance, hgP, G, hG01, hGiff, hGsnc⟩

end LogResolutionAux

section AmpleAux

open Filter

/-- On an integral scheme, the divisorial sheaf of a Cartier divisor is the sheaf of a Cartier
divisor in the sense of local equations. -/
private theorem exists_sheaf_iso_divisorialSheaf {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor,
      Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

private theorem nonempty_divisorialSheaf_add_iso {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

private theorem nonempty_divisorialSheaf_nsmul_iso {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {W : Divisor X} (hW : W.IsCartier)
    {C : X.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C)
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • W).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (n • C)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_nsmul, one_nsmul]
    exact ⟨e⟩
  | succ n hn ih =>
    obtain ⟨ie⟩ := ih
    rw [succ_nsmul, succ_nsmul]
    exact nonempty_divisorialSheaf_add_iso (hW.nsmul n) hW ie e

private theorem isRelativelyAmpleCartier_of_iso' {X Z : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {f : X ⟶ Z} [QuasiCompact f]
    {D : Divisor X} (hD : D.IsCartier) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E)
    (h : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E)) :
    IsRelativelyAmpleCartier f D := by
  have := hD.isInvertibleModule_divisorialSheaf
  refine MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hD fun y => ?_
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso
      e.symm)).mp hamp⟩

private theorem isRelativelyAmple_sheaf_of_iso' {X Z : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {f : X ⟶ Z} {D : Divisor X}
    (hD : IsRelativelyAmpleCartier f D) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have h := IsRelativelyAmpleCartier.isRelativelyAmple hD
  have := hD.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

private theorem isRelativelyAmple_add_zsmul_of_cartier' {Z Y S : Scheme.{0}} [IsNoetherian S]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Z.CartierDivisor} (hH : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H))
    {A : Y.CartierDivisor} (hA : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A))
    {B : Z.CartierDivisor}
    (hB : Nonempty (MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A))) :
    ∀ᶠ c : ℤ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (H + c • B)) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hL : Stacks.RelativeAmple.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
      hfqc).mpr hH
  have hM : Stacks.RelativeAmple.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover g _
      hgqc).mpr hA
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g _ _ hL hM
  refine eventually_atTop.mpr ⟨n, fun c hc => ?_⟩
  lift c to ℕ using (Int.natCast_nonneg n).trans hc
  have hc' : n ≤ c := by exact_mod_cast hc
  obtain ⟨eB⟩ := hB
  obtain ⟨eC⟩ := MMP.Fourfold.nonempty_lineBundle_int_smul_iso B (c : ℤ)
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule f (MMP.CartierDivisor.sheaf H)
      (MMP.CartierDivisor.sheaf A) c ≅ MMP.CartierDivisor.sheaf (H + (c : ℤ) • B) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Z (Iso.refl _)
        (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso f _ c ≪≫
          Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Z _ _ eB.symm c ≪≫ eC.symm) ≪≫
      MMP.CartierDivisorSheaf.sheafMulIso H ((c : ℤ) • B)
  exact MMP.Mori.IsRelativelyAmple.of_stacks _ _
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp (hn c hc'))

/-- Let `S` be Noetherian, `f : Z ⟶ Y` and `g : Y ⟶ S` projective morphisms of normal integral
Noetherian schemes, `H` an `f`-ample Cartier divisor on `Z`, `L` a `g`-ample Cartier divisor on
`Y` and `M` a Cartier divisor on `Z` with `𝒪_Z(M) ≅ f^*𝒪_Y(L)`. Then `H + nM` is
`(f ≫ g)`-ample for all large natural numbers `n`. -/
private theorem eventually_isRelativelyAmpleCartier_add_nsmul_of_iso_pullback'
    {Z Y S : Scheme.{0}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Divisor Z} (hH : IsRelativelyAmpleCartier f H)
    {L : Divisor Y} (hL : IsRelativelyAmpleCartier g L)
    {M : Divisor Z} (hM : M.IsCartier)
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L.divisorialSheaf) :
    ∀ᶠ n : ℕ in atTop, IsRelativelyAmpleCartier (f ≫ g) (H + n • M) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hHc := hH.1
  have hLc := hL.1
  obtain ⟨Hc, ⟨eH⟩⟩ := exists_sheaf_iso_divisorialSheaf hHc
  obtain ⟨Lc, ⟨eL⟩⟩ := exists_sheaf_iso_divisorialSheaf hLc
  obtain ⟨Bc, ⟨eM⟩⟩ := exists_sheaf_iso_divisorialSheaf hM
  have hHamp := isRelativelyAmple_sheaf_of_iso' hH eH
  have hLamp := isRelativelyAmple_sheaf_of_iso' hL eL
  have eB : MMP.CartierDivisor.sheaf Bc ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf Lc) :=
    eM.symm ≪≫ e ≪≫ (Scheme.Modules.pullback f).mapIso eL
  have ev := isRelativelyAmple_add_zsmul_of_cartier' hf hg hHamp hLamp ⟨eB⟩
  have ev' : ∀ᶠ ν : ℕ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (Hc + (ν : ℤ) • Bc)) :=
    tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev', eventually_ge_atTop 1] with ν hν hν1
  have hνc : (ν • M).IsCartier := hM.nsmul ν
  obtain ⟨ie⟩ := nonempty_divisorialSheaf_add_iso hHc hνc eH
    (nonempty_divisorialSheaf_nsmul_iso hM eM ν hν1).some
  rw [natCast_zsmul] at hν
  haveI : QuasiCompact (f ≫ g) := inferInstance
  exact isRelativelyAmpleCartier_of_iso' (hHc.add hνc) ie hν

/-- **Anti-ample divisors on a tower.** Let `h : Y ⟶ W` and `P : W ⟶ X` be projective morphisms of
normal varieties, `h` dominant, `Dh` a Cartier divisor on `Y` with `-Dh` `h`-ample and `D₁` a
Cartier divisor on `W` with `-D₁` `P`-ample. Then for some `n`, `-(Dh + n h^*D₁)` is
`(h ≫ P)`-ample. -/
private theorem exists_nsmul_isRelativelyAmpleCartier {Y W X : Scheme.{0}} [IsNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {h : Y ⟶ W} [IsDominant h] {P : W ⟶ X} (hh : IsProjective h) (hP : IsProjective P)
    {Dh : Divisor Y} (hDh : IsRelativelyAmpleCartier h (-Dh))
    {D₁ : Divisor W} (hD₁ : IsRelativelyAmpleCartier P (-D₁)) :
    ∃ (n : ℕ) (N : Divisor Y)
      (hB : ∀ Z : irreducibleComponents Y, h (componentGenericPoint Y Z) ∉ D₁.supp),
      N.IsCartier ∧ D₁.IsPullback h hB N ∧ IsRelativelyAmpleCartier (h ≫ P) (-(Dh + n • N)) := by
  have hD₁c : D₁.IsCartier := by simpa using hD₁.1.neg
  obtain ⟨hMc, ⟨e⟩⟩ := Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso
    h hD₁.1
  obtain ⟨n, hn⟩ := (eventually_isRelativelyAmpleCartier_add_nsmul_of_iso_pullback' hh hP hDh hD₁
    hMc e).exists
  have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h D₁
  have hB' := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h (-D₁)
  have hpN := Divisor.isPullback_pullback (f := h) hD₁c hB
  have hpM := Divisor.isPullback_pullback (f := h) hD₁.1 hB'
  have hpN' : ((-1 : ℤ) • D₁).IsPullback h (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
      h ((-1 : ℤ) • D₁)) ((-1 : ℤ) • D₁.pullback hD₁c hB) :=
    hpN.zsmul hD₁c (-1) _
  have hMN : (-D₁).pullback hD₁.1 hB' = -(D₁.pullback hD₁c hB) := by
    have := hpM.eq hD₁.1 (hpN'.of_eq (by simp : (-1 : ℤ) • D₁ = -D₁))
    simpa using this
  refine ⟨n, D₁.pullback hD₁c hB, hB,
    (Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso h hD₁c).1,
    hpN, ?_⟩
  rw [hMN] at hn
  have : -(Dh + n • D₁.pullback hD₁c hB) = -Dh + n • (-(D₁.pullback hD₁c hB)) := by
    rw [smul_neg]
    abel
  rw [this]
  exact hn

end AmpleAux

section ExceptionalAux

/-- A divisor over a normal variety is exceptional (in the sense of Kollár–Mori) if and only if
its center has codimension at least two. -/
private theorem divisorOver_isExceptional_iff_two_le_coheight {k : Type} [Field k]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (hX : IsNormalVariety k sX)
    (D : DivisorOver k sX) :
    D.IsExceptional ↔ 2 ≤ Order.coheight (D.f D.E.genericPoint) := by
  have := D.isLocallyNoetherian
  have := D.isNormal
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  unfold DivisorOver.IsExceptional
  rw [MMP.Positivity.isExceptional_toRationalMap_iff]
  have hcl : TopologicalSpace.Closeds.closure (D.f '' (D.E.idealSheaf.support : Set D.Y)) =
      ⟨(D.center : Set X), D.center.isClosed⟩ := TopologicalSpace.Closeds.ext rfl
  rw [hcl, closedsCodimension_coe, MMP.Positivity.DivisorOver.codimension_center]

section Coefficients

variable {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} [IsDominant f]

/-- The coefficient along `H` of the pull-back of a Cartier divisor `C` vanishes when `C` has
coefficient zero along every prime divisor through `f(η_H)`. -/
private theorem coeff_isPullback_eq_zero_of_forall {C : Divisor X} (hCc : C.IsCartier)
    {hC : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ C.supp}
    {C' : Divisor Y} (h : C.IsPullback f hC C') (H : MMP.Mori.PrimeDivisor Y)
    (h0 : ∀ Γ : MMP.Mori.PrimeDivisor X, f H.genericPoint ∈ Γ.support → C.coeff Γ = 0) :
    C'.coeff H = 0 := by
  set x := f H.genericPoint with hx
  obtain ⟨V, hV, φ, hφ⟩ := hCc x
  set Z0 := MMP.Mori.pointComponent x with hZ0
  set g := MMP.Threefold.Mori.Helpers.evalFF Z0 (φ : MMP.Mori.RationalFunctions X) with hgdef
  have hg : g ≠ 0 := (φ.isUnit.map _).ne_zero
  rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF h hφ H hV Z0]
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := f) H
    (fun _ : Unit => g) (fun _ => hg) (fun _ => 1) fun Γ hΓ => by
      have hZ : Γ.component = Z0 := Subsingleton.elim
        (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
      have e := hφ Γ ⟨x, hΓ, hV⟩
      rw [h0 Γ hΓ, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ] at e
      have e' : Scheme.ord g Γ.genericPoint = 0 := e.symm
      simp [e']
  simpa using key

end Coefficients

end ExceptionalAux

section Main

open TopologicalSpace MMP.Resolution

/-- The reduced divisor of an `ℝ`-divisor is a boundary. -/
private theorem isBoundary_toRDivisor_reducedDivisor {X : Scheme.{0}} (Δ : RDivisor X) :
    IsBoundary (Divisor.toRDivisor (MMP.Intersection.reducedDivisor Δ)) := by
  intro E
  have h01 : (MMP.Intersection.reducedDivisor Δ).coeff E = 0 ∨
      (MMP.Intersection.reducedDivisor Δ).coeff E = 1 := by
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  rw [Divisor.coeff_toRDivisor]
  rcases h01 with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- The pull-back of an effective Cartier divisor under a dominant morphism is effective. -/
private theorem nonneg_of_isPullback {W Y : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {h : Y ⟶ W} [IsDominant h] {D₁ : Divisor W} (hD₁0 : 0 ≤ D₁) (hD₁c : D₁.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, h (componentGenericPoint Y Z) ∉ D₁.supp}
    {N : Divisor Y} (hpN : D₁.IsPullback h hB N) : 0 ≤ N := by
  have hLc : MMP.Fourfold.RDivisor.IsRCartier (Divisor.toRDivisor D₁) :=
    ⟨1, fun _ => 1, fun _ => D₁, fun _ => hD₁c, by simp⟩
  have hL0 : 0 ≤ Divisor.toRDivisor D₁ := fun Q => by
    have h1 : (0 : ℤ) ≤ D₁.coeff Q := hD₁0 Q
    have h2 : (0 : ℝ) ≤ (D₁.coeff Q : ℝ) := by exact_mod_cast h1
    rw [← Divisor.coeff_toRDivisor] at h2
    exact h2
  have hG : IsRCartierPullback h (Divisor.toRDivisor D₁) (Divisor.toRDivisor N) :=
    ⟨1, fun _ => 1, fun _ => D₁, fun _ => N, fun _ => hD₁c, by simp,
      fun _ => ⟨hB, hpN⟩, by simp⟩
  have := (MMP.Fourfold.isEffective_of_isRCartierPullback h hLc hL0).2 _ hG
  intro Q
  have h1 : (0 : ℝ) ≤ (N.coeff Q : ℝ) := by
    rw [← Divisor.coeff_toRDivisor]
    exact this Q
  show (0 : ℤ) ≤ N.coeff Q
  exact_mod_cast h1

/-- If a Cartier divisor `D` satisfies `D = e F` as `ℚ`-divisors, its coefficients are `e` times
those of `F`. -/
private theorem coeff_eq_mul_of_toQDivisor_eq {Y : Scheme.{0}} {Dh : Divisor Y} {Fh : QDivisor Y}
    {e : ℕ} (hDhF : Divisor.toQDivisor Dh = (e : ℚ) • Fh) (Q : Mori.PrimeDivisor Y) :
    (Dh.coeff Q : ℚ) = e * Fh.coeff Q := by
  simpa using congrArg (fun G : QDivisor Y => G.coeff Q) hDhF

/-- A Cartier divisor which is a multiple of an effective `ℚ`-divisor is effective. -/
private theorem nonneg_of_toQDivisor_eq_nsmul {Y : Scheme.{0}} {Dh : Divisor Y} {Fh : QDivisor Y}
    {e : ℕ} (hFh0 : 0 ≤ Fh) (hDhF : Divisor.toQDivisor Dh = (e : ℚ) • Fh) : 0 ≤ Dh := fun Q => by
  have h1 := coeff_eq_mul_of_toQDivisor_eq hDhF Q
  have h2 : (0 : ℚ) ≤ Fh.coeff Q := by simpa [DivisorWithCoeffs.coeff_apply] using hFh0 Q
  have h3 : (0 : ℚ) ≤ Dh.coeff Q := by rw [h1]; positivity
  simpa [DivisorWithCoeffs.coeff_apply] using (by exact_mod_cast h3 : (0 : ℤ) ≤ Dh.coeff Q)

/-- Let `P : W ⟶ X` be a projective birational morphism from a smooth quasi-projective variety onto
a normal variety `X` over `ℂ`, and `D₁` an effective Cartier divisor on `W`, every component of
which is `P`-exceptional, such that `-D₁` is `P`-ample. Then for every `ℝ`-divisor `Δ` on `X` there
are a projective log resolution `g : Y ⟶ X` of `(X, Supp Δ)` and an effective Cartier divisor `F`
on `Y`, every component of which is `g`-exceptional, such that `-F` is `g`-ample. -/
private theorem exists_main {X W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (Δ : RDivisor X) {P : W ⟶ X}
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hWqp : Mori.IsQuasiProjectiveVariety ℂ (P ≫ sX)) (hWsm : IsSmoothScheme (P ≫ sX))
    (hPproj : IsProjective P) (hPb : IsBirationalMorphism P)
    {D₁ : Divisor W} (hD₁0 : 0 ≤ D₁) (hD₁c : D₁.IsCartier)
    (hD₁exc : ∀ Q : Mori.PrimeDivisor W, D₁.coeff Q ≠ 0 → IsExceptionalPrimeDivisor sX P Q)
    (hD₁amp : IsRelativelyAmpleCartier P (-D₁)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X),
      IsLogResolution sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor Δ)) g ∧
      IsProjective g ∧
      ∃ (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y) (F : Divisor Y),
        F.IsCartier ∧ 0 ≤ F ∧
        (∀ Q : Mori.PrimeDivisor Y, F.coeff Q ≠ 0 → IsExceptionalPrimeDivisor sX g Q) ∧
        IsRelativelyAmpleCartier g (-F) := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  haveI := hXv
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsProper P := hPproj.isProper
  have hWv : AlgebraicGeometry.IsVariety ℂ (P ≫ sX) := ((isQuasiProjectiveVariety_iff ℂ _).1 hWqp).1
  haveI := hWv
  haveI : IsIntegral W := hWv.toIsIntegral
  have hWn : IsNormalVariety ℂ (P ≫ sX) := ⟨hWv, inferInstance⟩
  haveI : IsNoetherian W := isNoetherian_of_locallyOfFiniteType (P ≫ sX)
  set B : RDivisor X := Divisor.toRDivisor (MMP.Intersection.reducedDivisor Δ)
  have hB : IsBoundary B := isBoundary_toRDivisor_reducedDivisor Δ
  set T : Set W := P ⁻¹' (B.supp : Set X) ∪ (Mori.exceptionalSet P : Set W) with hTdef
  have hTc : IsClosed T :=
    (B.supp.isClosed.preimage P.continuous).union (Mori.exceptionalSet P).isClosed
  have hηT : genericPoint W ∉ T := by
    have h := genericPoint_notMem_of_isBirationalMorphism hX B P hWv hPb
    rintro (h1 | h2)
    exacts [h.1 h1, h.2 h2]
  have hDfin := finite_setOf_support_subset hTc fun h' => hηT (h' ▸ Set.mem_univ _)
  have hTD := fun y : W => mem_sup_support_of_coheight_eq_one (y := y) hTc hDfin
  obtain ⟨Y, h, hhres, -, hhsnc, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset (P ≫ sX) hWn
      hDfin.toFinset
  haveI : IsProper h := hhres.isProjective.isProper
  have hlog := isLogResolution_comp sX hX B hB P hPb (P ≫ sX) rfl hWv hDfin.toFinset
    (fun y hy hh => hTD y hy hh) h hhres hhsnc
  have hhProj : IsProjective h := hhres.isProjective
  have hProj : IsProjective (h ≫ P) := MMP.isProjective_comp hhProj hPproj
  have hYv : AlgebraicGeometry.IsVariety ℂ (h ≫ P ≫ sX) := hhres.isVariety_source
  have hYsm : IsSmoothScheme (h ≫ P ≫ sX) := hhres.isSmoothScheme
  haveI := hYv
  haveI : IsIntegral Y := hYv.toIsIntegral
  obtain ⟨hLNY, hNY⟩ := MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
    hYsm
  haveI := hLNY
  haveI := hNY
  haveI : LocallyOfFiniteType (h ≫ P ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact (h ≫ P ≫ sX) := hYv.toQuasiCompact
  haveI hCY : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (h ≫ P ≫ sX)
  have hYn : IsNormalVariety ℂ (h ≫ P ≫ sX) := ⟨hYv, hNY⟩
  have hhb : IsBirationalMorphism h := hhres.isBirationalMorphism
  haveI : IsDominant h := hhb.isDominant
  have hcartW : ∀ G : Divisor W, G.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hWsm
  have hQF : MMP.Fourfold.IsQFactorial (P ≫ sX) := ⟨hWn, fun G => ⟨1, one_pos, hcartW _⟩⟩
  have hAmple : HasAmpleInvertibleSheaf W :=
    (hasAmpleInvertibleSheaf_iff W).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine _
        ((isQuasiProjectiveVariety_iff ℂ _).1 hWqp).2)
  have hhm : IsProjectiveMorphism h :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf h hAmple).1 hhProj
  obtain ⟨Fh, e, he, hFh0, hFhexc, Dh, hDhc, hDhF, hDha⟩ :=
    MMP.Mori.exists_isRelativelyAmple_neg_smul_of_isExceptional (P ≫ sX) (h ≫ P ≫ sX) hQF hYn h
      rfl hhm hhb
  haveI : QuasiCompact h := by haveI := hhProj.isProper; infer_instance
  have hDhamp : IsRelativelyAmpleCartier h (-Dh) :=
    MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hDhc.neg hDha
  obtain ⟨n, N, _, hNc, hpN, hamp⟩ :=
    exists_nsmul_isRelativelyAmpleCartier (h := h) (P := P) hhProj hPproj hDhamp hD₁amp
  have hN0 : 0 ≤ N := nonneg_of_isPullback hD₁0 hD₁c hpN
  have hDh0 : 0 ≤ Dh := nonneg_of_toQDivisor_eq_nsmul hFh0 hDhF
  obtain ⟨n₀, hn₀⟩ := exists_topologicalKrullDim_eq hXv
  have hdimW : topologicalKrullDim W = topologicalKrullDim X :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (P ≫ sX) hPb).symm
  have hhb' : IsBirationalMorphism (h ≫ P) := isBirationalMorphism_comp hhb hPb
  have h2 : ∀ Q : Mori.PrimeDivisor Y, 2 ≤ Order.coheight (P (h Q.genericPoint)) →
      IsExceptionalPrimeDivisor sX (h ≫ P) Q := fun Q hQ =>
    isExceptionalPrimeDivisor_of_two_le_coheight hX (h ≫ P) (by rw [Category.assoc]; exact hYn)
      hhb' Q (by rw [Scheme.Hom.comp_apply]; exact hQ)
  refine ⟨Y, h ≫ P, hlog, hProj, hLNY, hNY, hCY, Dh + n • N, hDhc.add (hNc.nsmul n), ?_, ?_,
    hamp⟩
  · exact add_nonneg hDh0 (nsmul_nonneg hN0 n)
  · intro Q hQ
    have hcase : Dh.coeff Q ≠ 0 ∨ N.coeff Q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hQ
      simp [DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply, hcon.1, hcon.2]
    refine h2 Q ?_
    rcases hcase with hA | hBne
    · have hFQ : Fh.coeff Q ≠ 0 := by
        intro h0
        have h1 := coeff_eq_mul_of_toQDivisor_eq hDhF Q
        rw [h0, mul_zero] at h1
        exact hA (by exact_mod_cast h1)
      have hex := hFhexc Q hFQ
      have hc := (divisorOver_isExceptional_iff_two_le_coheight hWn ⟨Y, h, hYn, hhb, Q⟩).1 hex
      exact hc.trans (MMP.Flips.coheight_le_coheight_map sX (P ≫ sX) hXv hWv P rfl hdimW _)
    · obtain ⟨Γ, hΓ, hΓne⟩ : ∃ Γ : Mori.PrimeDivisor W,
          h Q.genericPoint ∈ Γ.support ∧ D₁.coeff Γ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hBne (coeff_isPullback_eq_zero_of_forall (f := h) hD₁c hpN Q hcon)
      have hex := two_le_coheight_of_isExceptionalPrimeDivisor hn₀ (hD₁exc Γ hΓne)
      have hspec : Γ.genericPoint ⤳ h Q.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hΓ
      have hspec' : P Γ.genericPoint ⤳ P (h Q.genericPoint) := hspec.map P.continuous
      exact hex.trans (Order.coheight_anti (Scheme.le_iff_specializes.mpr hspec'))

end Main

/-- **Log resolutions with an anti-ample exceptional divisor** (BCHM §3.1). Let `X` be a normal
quasi-projective variety over `ℂ` and `Δ` an `ℝ`-divisor on `X`. There are a smooth variety `Y`,
a projective birational morphism `g : Y ⟶ X` which is a log resolution of `(X, Supp Δ)`, and an
effective Cartier divisor `F` on `Y`, every component of which is `g`-exceptional, such that `-F`
is `g`-ample. -/
@[mmp "lem_bpr_antiample_log_resolution"]
public theorem exists_isLogResolution_isRelativelyAmpleCartier_neg {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) (hXq : Mori.IsQuasiProjectiveVariety ℂ sX)
    (Δ : RDivisor X) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X),
      IsLogResolution sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor Δ)) g ∧
      IsProjective g ∧
      ∃ (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y) (F : Divisor Y),
        F.IsCartier ∧ 0 ≤ F ∧
        (∀ P : Mori.PrimeDivisor Y, F.coeff P ≠ 0 → IsExceptionalPrimeDivisor sX g P) ∧
        IsRelativelyAmpleCartier g (-F) := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.1
  haveI := hXv
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType sX
  obtain ⟨W₀, f₀, hres₀, -, -, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX ∅
  obtain ⟨W, r, hWqp, hWsm, hrP, hrB, hLN, hN, hC, D₁, hD₁0, hD₁c, hD₁exc, hD₁amp⟩ :=
    MMP.Mori.exists_isRelativelyAmpleCartier_neg_of_isExceptionalPrimeDivisor hXq
      hres₀.isVariety_source hres₀.isSmoothScheme hres₀.isProjective hres₀.isBirationalMorphism
  haveI := hLN
  haveI := hN
  haveI := hC
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hWv : AlgebraicGeometry.IsVariety ℂ (r ≫ f₀ ≫ sX) :=
    ((isQuasiProjectiveVariety_iff ℂ _).1 hWqp).1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsIntegral W₀ := hres₀.isVariety_source.toIsIntegral
  exact exists_main hX Δ (P := r ≫ f₀) (by rw [Category.assoc]; exact hWqp)
    (by rw [Category.assoc]; exact hWsm) (MMP.isProjective_comp hrP hres₀.isProjective)
    (isBirationalMorphism_comp hrB hres₀.isBirationalMorphism) hD₁0 hD₁c hD₁exc hD₁amp

end MMP.Flips
