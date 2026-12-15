module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Vanishing.SncDirectImageCohomology
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.Regularity
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.GlobalGeneration
public import MMP.AlgebraicGeometry.Cohomology.GrothendieckVanishing
public import MMP.AlgebraicGeometry.Cohomology.ProperHigherDirectImageCoherent
public import MMP.AlgebraicGeometry.Cohomology.ProjectionFormulaVectorBundle
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Vanishing.KodairaCharZero
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Positivity.RationalAmpleCombination

/-!
# Global generation of twisted higher direct images of snc adjoint sheaves

Let `f : V ⟶ Y` be a morphism of projective varieties over `ℂ` with `V` smooth, let `K_V` be a
canonical divisor of `V`, and let `B` be a `ℚ`-divisor on `V` with simple normal crossing support
and coefficients in `[0, 1]`. Let `M` be a Cartier divisor on `V` with `M - (K_V + B) ∼_ℚ f^*H`
for an ample `ℚ`-Cartier divisor `H` on `Y`, and let `L` be an ample and globally generated
invertible sheaf on `Y`. If `dim Y ≤ n`, then `R^q f_* 𝒪_V(M) ⊗ L^{⊗n}` is globally generated
for every `q ≥ 0`.

The proof shows that `R^q f_* 𝒪_V(M) ⊗ L^{⊗n}` is `0`-regular with respect to `L` in the sense
of Castelnuovo–Mumford: the cohomology `Hⁱ` for `i > n` vanishes by Grothendieck vanishing, and
for `1 ≤ i ≤ n` it vanishes by Kollár's vanishing theorem applied to `M + (n - i) f^*D_L`, where
`𝒪_Y(D_L) ≅ L`. Mumford's theorem then gives global generation.

## Main results

* `Mori.isGloballyGenerated_rightDerived_pushforward_divisorialSheaf_tensorPow`:
  `R^q f_* 𝒪_V(M) ⊗ L^{⊗n}` is globally generated.

## Implementation notes

* `V` and `Y` carry structure morphisms `sV`, `sY` to `Spec ℂ`, and `f ≫ sY = sV` says that `f`
  is a morphism over `ℂ`. The morphism `f` is then projective, so it is not assumed to be.
* Popa and Schnell take `n = dim Y`; only `dim Y ≤ n` is needed, which is the form used here.
* `Y` is an arbitrary projective variety, not necessarily normal, so the ample `ℚ`-Cartier
  divisor `H` is given through an ample invertible sheaf `A` on `Y`, standing for `𝒪_Y(mH)` with
  `m > 0` and `mH` Cartier. The relation `M - (K_V + B) ∼_ℚ f^*H` then says: for some `m > 0`,
  `m(M - (K_V + B))` is an integral divisor `D` with `𝒪_V(D) ≅ f^*A`. This is the hypothesis of
  `Mori.subsingleton_cohomologyOverField_rightDerived_pushforward_divisorialSheaf`, and it is
  equivalent to `M - (K_V + B) ∼_ℚ f^*H` whenever `H` is a `ℚ`-Cartier divisor.
* `R^q f_*` is the `q`-th right derived functor of `Scheme.Modules.pushforward f`, `𝒪_V(M)` is
  `Mori.Divisor.divisorialSheaf`, `L^{⊗n}` is `Intersection.Scheme.Modules.tensorPow`, and global
  generation is `Intersection.IsGloballyGenerated`.

## References

* [M. Popa, C. Schnell, *On direct images of pluricanonical bundles*][PopaSchnell2014]
* [J. Kollár, *Higher direct images of dualizing sheaves I*][Kollar1986]
* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], Theorem 1.8.5
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace MMP.Mori

section KollarGlobalGenerationHelpers

open MMP.Intersection.Scheme.Modules (tensorPow tensorZPow)

/-- On a smooth scheme every divisor is Cartier. -/
private theorem isCartier_of_isSmoothScheme_aux {V : Scheme.{0}} {sV : V ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian V] [IsNormal V] (hsm : IsSmoothScheme sV) (D : Divisor V) :
    D.IsCartier := by
  induction D using Finsupp.induction_linear with
  | zero => exact Divisor.isCartier_zero
  | add f g hf hg => exact hf.add hg
  | single E n =>
    simpa [Finsupp.smul_single] using
      (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hsm E).zsmul n

/-- An invertible module is a line bundle (locally free of rank one). -/
private theorem isLineBundle_of_isInvertible_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    MMP.Intersection.Scheme.Modules.IsLineBundle L := by
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ :=
    (AlgebraicGeometry.isInvertible_iff_exists_restrict_iso_unit X L).1 ‹_› x
  exact ⟨U, hxU, ⟨e ≪≫ (Limits.coproductUniqueIso (fun _ : ULift.{0} (Fin 1) =>
    SheafOfModules.unit (U : Scheme.{0}).ringCatSheaf)).symm⟩⟩

/-- Tensor powers of an invertible module are invertible. -/
private theorem isInvertible_tensorPow_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (r : ℕ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPow L r) := by
  induction r with
  | zero => exact Stacks.Ample.isInvertibleModule_unit X
  | succ n ih =>
    have h1 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (tensorPow L n) :=
      ih
    have h2 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
    exact Stacks.Chow.isInvertible_tensorObj (tensorPow L n) L

/-- The tensor product of two invertible modules is invertible. -/
private instance isInvertible_tensor_aux {X : Scheme.{0}} (A L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (A ⊗ L : X.Modules) := by
  have h1 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property A := ‹_›
  have h2 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  exact Stacks.Chow.isInvertible_tensorObj A L

/-- `𝒪_V(k E) ≅ f^* L^{⊗ k}` if `𝒪_V(E) ≅ f^* L`. -/
private theorem nonempty_divisorialSheaf_nsmul_iso_pullback_tensorPow {V Y : Scheme.{0}}
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] (f : V ⟶ Y) (L : Y.Modules)
    {E : Divisor V} (hE : E.IsCartier)
    (e : E.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L) (k : ℕ) :
    Nonempty ((k • E).divisorialSheaf ≅ (Scheme.Modules.pullback f).obj (tensorPow L k)) := by
  induction k with
  | zero =>
    exact ⟨eqToIso (by rw [zero_nsmul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Scheme.Modules.pullbackUnitIso f).symm⟩
  | succ k ih =>
    obtain ⟨ek⟩ := ih
    exact ⟨eqToIso (by rw [succ_nsmul]) ≪≫ ((hE.nsmul k).divisorialSheafTensorIso hE).symm ≪≫
      tensorIso ek e ≪≫ (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso f _ _).symm⟩

private instance isInvertible_tensorPow_inst {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (r : ℕ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPow L r) :=
  isInvertible_tensorPow_aux L r

/-- `A ⊗ L^{⊗ k}` is ample if `A` and `L` are. -/
private theorem isAmple_tensor_tensorPow_aux {Y : Scheme.{0}} (A L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hA : Stacks.Ample.IsAmple Y A) (hL : Stacks.Ample.IsAmple Y L) (k : ℕ) :
    Stacks.Ample.IsAmple Y (A ⊗ tensorPow L k : Y.Modules) := by
  induction k with
  | zero =>
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      (Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor Y A)).mpr hA
  | succ k ih =>
    have h := ih.tensorModules hL
    have h' : Stacks.Ample.IsAmple Y ((A ⊗ tensorPow L k) ⊗ L : Y.Modules) := h
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ (α_ A (tensorPow L k) L)).mp h'

/-- **Twisting by a pull-back.** Let `f : V ⟶ Y` be a morphism with `V` smooth, `M` a Cartier
divisor, `D` a divisor with `D = m (M - (K + B))` and `𝒪_V(D) ≅ f^* A`, and `L` an invertible
sheaf on `Y`. For every `c`, the Cartier divisor `M' = M + c E`, where `𝒪_V(E) ≅ f^* L`, has
`𝒪_V(M') ≅ 𝒪_V(M) ⊗ f^* L^{⊗ c}` and `m (M' - (K + B))` has sheaf `f^* (A ⊗ L^{⊗ mc})`. -/
private theorem exists_twist_aux {V Y : Scheme.{0}} {sV : V ⟶ Spec (.of ℂ)} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] (hVsm : IsSmoothScheme sV)
    (f : V ⟶ Y) (K : Divisor V) (B : QDivisor V) (M : Divisor V) (hM : M.IsCartier) (m : ℕ)
    (D : Divisor V)
    (hD : Divisor.toQDivisor D = (m : ℚ) • (Divisor.toQDivisor M - (Divisor.toQDivisor K + B)))
    (A : Y.Modules) (eD : D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (c : ℕ) :
    ∃ M' : Divisor V, M'.IsCartier ∧
      Nonempty (M'.divisorialSheaf ≅
        M.divisorialSheaf ⊗ (Scheme.Modules.pullback f).obj (tensorPow L c)) ∧
      ∃ D' : Divisor V,
        Divisor.toQDivisor D' =
          (m : ℚ) • (Divisor.toQDivisor M' - (Divisor.toQDivisor K + B)) ∧
        Nonempty (D'.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj (A ⊗ tensorPow L (m * c))) := by
  haveI := MMP.Mori.isInvertible_pullback_obj f L
  obtain ⟨E, hE, ⟨eE⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso
    ((Scheme.Modules.pullback f).obj L)
  have hDc : D.IsCartier := isCartier_of_isSmoothScheme_aux hVsm D
  obtain ⟨ec⟩ := nonempty_divisorialSheaf_nsmul_iso_pullback_tensorPow f L hE eE c
  obtain ⟨emc⟩ := nonempty_divisorialSheaf_nsmul_iso_pullback_tensorPow f L hE eE (m * c)
  refine ⟨M + c • E, hM.add (hE.nsmul c),
    ⟨((hM.divisorialSheafTensorIso (hE.nsmul c))).symm ≪≫ tensorIso (Iso.refl _) ec⟩,
    D + (m * c) • E, ?_,
    ⟨((hDc.divisorialSheafTensorIso (hE.nsmul (m * c)))).symm ≪≫ tensorIso eD emc ≪≫
      (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso f _ _).symm⟩⟩
  rw [map_add, map_add, hD, map_nsmul, map_nsmul]
  module

end KollarGlobalGenerationHelpers

/-- **Kollár's global generation** (Kollár; Popa–Schnell). Let `f : V ⟶ Y` be a morphism of
projective varieties over `ℂ`, with `V` smooth and canonical divisor `K`, let `B` be a `ℚ`-divisor
with snc support and coefficients in `[0, 1]`, and let `M` be a Cartier divisor such that for some
`m > 0` the divisor `m(M - (K + B))` is integral with associated sheaf isomorphic to `f^*A` for an
ample invertible sheaf `A` on `Y` (that is, `M - (K + B) ∼_ℚ f^*H` for the ample `ℚ`-Cartier
divisor `H = A / m`). If `L` is an ample and globally generated invertible sheaf on `Y` and
`dim Y ≤ n`, then `R^q f_* 𝒪_V(M) ⊗ L^{⊗n}` is globally generated for every `q`. -/
@[mmp "prop_wpos_kollar_global_generation"]
public theorem isGloballyGenerated_rightDerived_pushforward_divisorialSheaf_tensorPow
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) [IsProjectiveVariety ℂ sY]
    {V : Scheme.{0}} (sV : V ⟶ Spec (.of ℂ)) [IsProjectiveVariety ℂ sV]
    (hVsm : IsSmoothScheme sV) [IsLocallyNoetherian V] [IsNormal V] (f : V ⟶ Y)
    (hfs : f ≫ sY = sV)
    {d : ℕ} (K : Divisor V) (hK : K.IsCanonicalDivisor sV d)
    (B : QDivisor V) (hB : B.IsSNC sV) (hB0 : ∀ E, 0 ≤ B E) (hB1 : ∀ E, B E ≤ 1)
    (M : Divisor V) (hM : M.IsCartier)
    (A : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Stacks.Ample.IsAmple Y A)
    (hlin : ∃ m : ℕ, 0 < m ∧ ∃ D : Divisor V,
      Divisor.toQDivisor D = (m : ℚ) • (Divisor.toQDivisor M - (Divisor.toQDivisor K + B)) ∧
      Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A))
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hL : Stacks.Ample.IsAmple Y L) (hLgg : MMP.Intersection.IsGloballyGenerated L)
    {n : ℕ} (hdim : topologicalKrullDim Y ≤ n) (q : ℕ) :
    MMP.Intersection.IsGloballyGenerated
      (((Scheme.Modules.pushforward f).rightDerived q).obj M.divisorialSheaf ⊗
        MMP.Intersection.Scheme.Modules.tensorPow L n) := by
  classical
  obtain ⟨hVvar, hVproj⟩ := (AlgebraicGeometry.isProjectiveVariety_iff ℂ sV).1 inferInstance
  obtain ⟨hYvar, hYproj⟩ := (AlgebraicGeometry.isProjectiveVariety_iff ℂ sY).1 inferInstance
  haveI := hVvar
  haveI := hYvar
  have hfproj : IsProjective f := by
    refine IsProjective.of_comp f sY ?_
    rw [hfs]
    exact (isProjective_iff_isProjectiveMorphism_of_isAffine sV).2 hVproj
  haveI : IsProper f := hfproj.isProper
  have hsYproj : IsProjective sY := (isProjective_iff_isProjectiveMorphism_of_isAffine sY).2 hYproj
  haveI : IsProper sY := hsYproj.isProper
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace sV
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated sY
  letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
  haveI : IsProper (Y ↘ Spec (.of ℂ)) := (inferInstance : IsProper sY)
  obtain ⟨m, hm, D, hD, ⟨eD⟩⟩ := hlin
  haveI hcohM : M.divisorialSheaf.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible V _ _
      hM.isInvertibleModule_divisorialSheaf
  haveI hcoh := MMP.isCoherent_rightDerived_pushforward_of_isProper f M.divisorialSheaf q
  have hBa : MMP.Intersection.IsAmple ℂ L := MMP.Intersection.isAmple_of_stacksIsAmple ℂ L hL
  have hreg : MMP.Cohomology.IsCastelnuovoMumfordRegular L (n : ℤ)
      (((Scheme.Modules.pushforward f).rightDerived q).obj M.divisorialSheaf) := by
    intro i hi
    by_cases hin : n < i
    · exact MMP.Cohomology.isZero_rightDerived_evaluation_top_of_topologicalKrullDim_le _ hdim hin
    · have hin' : i ≤ n := not_lt.1 hin
      have hc : (n : ℤ) - (i : ℤ) = ((n - i : ℕ) : ℤ) := by omega
      rw [hc]
      obtain ⟨M', hM'c, ⟨eM'⟩, D', hD', ⟨eD'⟩⟩ :=
        exists_twist_aux hVsm f K B M hM m D hD A eD L (n - i)
      haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
          (A ⊗ MMP.Intersection.Scheme.Modules.tensorPow L (m * (n - i)) : Y.Modules) :=
        inferInstance
      have hAamp : Stacks.Ample.IsAmple Y
          (A ⊗ MMP.Intersection.Scheme.Modules.tensorPow L (m * (n - i)) : Y.Modules) :=
        isAmple_tensor_tensorPow_aux A L hA hL _
      have hKv := subsingleton_cohomologyOverField_rightDerived_pushforward_divisorialSheaf
        sY sV hVsm f hfs hfproj K hK B hB hB0 hB1 M' hM'c
        (A ⊗ MMP.Intersection.Scheme.Modules.tensorPow L (m * (n - i)) : Y.Modules) hAamp
        ⟨m, hm, D', hD', ⟨eD'⟩⟩ i q hi
      have hz : Limits.IsZero (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerived
          i).obj (((Scheme.Modules.pushforward f).rightDerived q).obj M'.divisorialSheaf)) := by
        rw [ModuleCat.isZero_iff_subsingleton]
        exact hKv
      obtain ⟨pf⟩ := MMP.Intersection.Scheme.Modules.nonempty_rightDerived_tensorRight_pullback_iso
        f (MMP.Intersection.Scheme.Modules.tensorPow L (n - i))
        (isLineBundle_of_isInvertible_aux (MMP.Intersection.Scheme.Modules.tensorPow L (n - i))) q
      let e := ((Scheme.Modules.pushforward f).rightDerived q).mapIso eM' ≪≫
        pf.app M.divisorialSheaf
      exact hz.of_iso (((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)).rightDerived
        i).mapIso e.symm)
  have hgg := MMP.Cohomology.IsCastelnuovoMumfordRegular.isGloballyGenerated ℂ hBa hLgg hreg
  rw [MMP.Intersection.Scheme.Modules.tensorZPow_natCast] at hgg
  exact hgg

end MMP.Mori
