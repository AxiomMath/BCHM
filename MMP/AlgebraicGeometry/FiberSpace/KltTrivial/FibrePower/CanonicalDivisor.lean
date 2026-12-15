module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerCanonicalFormDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerDimension
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The canonical divisor of a fibre power

Let `k` be an algebraically closed field of characteristic zero, let `T` and `X` be `k`-varieties
with structure morphisms `s_T : T → Spec k` and `s_X : X → Spec k`, and let `h : V → T` be weakly
semistable with respect to an snc divisor `Σ_T` on `T` (`IsWeaklySemistableWithReducedFibres`),
with geometrically integral generic fibre. Let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre power
of `h`, with structure morphism `h^{(s)} : V^{(s)} → T`. Let `Ω` be a non-zero rational top form on
`X` and `p : V → X` a dominant morphism with `p ≫ s_X = h ≫ s_T` and `dim V = dim X`, let `ω_T` be
a non-zero rational top form on `T`, and let `K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` be the
relative canonical divisor and `K^{(s)} = ∑ᵢ πᵢ^* K_{V/T}` its fibre-power version on `V^{(s)}`,
where `πᵢ : V^{(s)} → V` is the `i`-th projection. Then `K^{(s)} + (h^{(s)})^* div_T(ω_T)` is a
canonical divisor of `V^{(s)}`.

On the smooth locus `V^sm` of `h`, `𝒪(K_{V/T}) ≅ Ω^d_{V^sm/T}`, `d = dim V - dim T`, so on the
smooth open set `V^{(s)}_∘ = ⋂ᵢ πᵢ⁻¹(V^sm)` the sheaf `𝒪(K^{(s)} + (h^{(s)})^* div_T(ω_T))` is
`⨂ᵢ πᵢ^* Ω^d_{V^sm/T} ⊗ (h^{(s)})^* Ω^{dim T}_T ≅ Ω^{dim V^{(s)}}_{V^{(s)}_∘}`; as the
complement of `V^{(s)}_∘` in the smooth locus of `V^{(s)}` has codimension at least two, the
isomorphism extends to the smooth locus.

## Main results

* `exists_isCanonicalDivisor_fibrePowerRelativeCanonicalDivisor_add_pullback` (in the namespace
  `IsWeaklySemistableWithReducedFibres`): `K^{(s)} + (h^{(s)})^* div_T(ω_T)` is (the `ℚ`-divisor
  of) a canonical divisor of `V^{(s)}`, of dimension `s (dim V - dim T) + dim T`.

## Implementation notes

* The fibre power is Mathlib's wide pullback `widePullback T (fun _ : Fin s => V) (fun _ => h)`
  with `h^{(s)} = WidePullback.base (fun _ : Fin s => h)`; it is a `k`-scheme through
  `h^{(s)} ≫ s_T`, and `V` is a `k`-scheme through `h ≫ s_T = p ≫ s_X`.
* `K^{(s)}` is a `ℚ`-divisor (`Flips.fibrePowerRelativeCanonicalDivisor`), while canonical divisors
  are integral divisors, so `K^{(s)} + (h^{(s)})^* div_T(ω_T)` is stated to be the `ℚ`-divisor of
  an integral divisor `K` which is a canonical divisor. The pull-back of the Cartier divisor
  `div_T(ω_T)` is `Mori.Divisor.pullback`.
* [Ambro2004, §2] considers the fibre powers of a semistable root model. The morphism `h` is any
  weakly semistable morphism with geometrically integral generic fibre and `p` any dominant
  morphism with `p ≫ s_X = h ≫ s_T`, `dim V = dim X` and `Ω ≠ 0`, properties which a semistable
  root model has. [Ambro2004] assumes `s ≥ 1`; for `s = 0` the fibre power is `T`, `K^{(0)} = 0`,
  and `div_T(ω_T)` is a canonical divisor of `T`.
* The fibre power is a normal projective variety; the instances `IsIntegral`,
  `IsLocallyNoetherian`, `IsNormal` and `CompactSpace` on it, and dominance of `h^{(s)}`, on which
  divisorial sheaves and pull-backs of divisors on `V^{(s)}` depend, are hypotheses.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

open MMP.Mori MMP.Flips

namespace PowerCanonicalAux

/-- A morphism sending a point to a generic point is dominant. -/
private theorem isDominant_of_isGenericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) {ξ : X}
    (hfξ : IsGenericPoint (f ξ) Set.univ) : IsDominant f :=
  ⟨Dense.mono (Set.singleton_subset_iff.2 ⟨ξ, rfl⟩) (dense_iff_closure_eq.2 hfξ.def)⟩

/-- Every rational `1`-canonical form is the `1`-canonical form of a rational top form. -/
private theorem exists_toPluriForms_eq' {k : Type u} [Field k] {V : Scheme.{u}} [IsIntegral V]
    {s : V ⟶ Spec (.of k)} {n : ℕ} (τ : RationalPluriForms s n 1) :
    ∃ ω : RationalTopForms s n, ω.toPluriForms s = τ := by
  letI := functionFieldAlgebra s
  let e := PiTensorProduct.subsingletonEquiv (R := V.functionField) (0 : Fin 1)
    (s := fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k])
  have key : ∀ ω' : PiTensorProduct V.functionField
      (fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k]),
      PiTensorProduct.tprod V.functionField (fun _ : Fin 1 => e ω') = ω' := by
    intro ω'
    calc PiTensorProduct.tprod V.functionField (fun _ : Fin 1 => e ω') = e.symm (e ω') := by
          show _ = (PiTensorProduct.subsingletonEquiv (R := V.functionField) (0 : Fin 1)
            (s := fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k])).symm (e ω')
          rw [PiTensorProduct.subsingletonEquiv_symm_apply]
          congr 1
          funext i
          fin_cases i
          simp
      _ = ω' := e.symm_apply_apply _
  exact ⟨e (τ : PiTensorProduct V.functionField
      (fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k])), key τ⟩

/-- The `1`-canonical form of the zero top form is zero. -/
private theorem toPluriForms_zero' {k : Type u} [Field k] {V : Scheme.{u}} [IsIntegral V]
    {s : V ⟶ Spec (.of k)} {n : ℕ} : (0 : RationalTopForms s n).toPluriForms s = 0 := by
  letI := functionFieldAlgebra s
  exact (PiTensorProduct.tprod V.functionField
    (s := fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k])).map_coord_zero (0 : Fin 1) rfl

/-- A rational `1`-canonical form is the form of a rational top form, with the same divisor
after an equality of structure morphisms. -/
private theorem exists_topForm_divisor_eq {k : Type u} [Field k] {V : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {s1 s2 : V ⟶ Spec (.of k)} [LocallyOfFiniteType s1] [LocallyOfFiniteType s2] (e : s1 = s2)
    {n : ℕ} (τ : RationalPluriForms s1 n 1) :
    ∃ ω : RationalTopForms s2 n, divisorOfForm (ω.toPluriForms s2) = divisorOfForm τ ∧
      (τ ≠ 0 → ω ≠ 0) := by
  subst e
  obtain ⟨ω, hω⟩ := exists_toPluriForms_eq' τ
  letI := functionFieldAlgebra s1
  refine ⟨ω, by rw [hω], fun h0 h1 => h0 ?_⟩
  rw [← hω, h1]
  exact (PiTensorProduct.tprod V.functionField
    (s := fun _ : Fin 1 => ⋀[V.functionField]^n Ω[V.functionField⁄k])).map_coord_zero (0 : Fin 1) rfl

/-- A dominant morphism of integral varieties over `k` does not raise dimension in the target. -/
private theorem dim_le_of_isDominant_aux {k : Type u} [Field k] {A B : Scheme.{u}}
    [IsIntegral A] [IsIntegral B] {sA : A ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)}
    [LocallyOfFiniteType sA] [LocallyOfFiniteType sB] (g : A ⟶ B) [IsDominant g]
    (hg : g ≫ sB = sA) : topologicalKrullDim B ≤ topologicalKrullDim A := by
  subst hg
  rw [MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg sB,
    MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg (g ≫ sB)]
  letI := functionFieldAlgebra sB
  letI := functionFieldAlgebra (g ≫ sB)
  letI := functionFieldMapAlgebra g
  haveI := isScalarTower_functionFieldMap sB g
  have h := trdeg_le_of_injective
    (IsScalarTower.toAlgHom k B.functionField A.functionField) (RingHom.injective _)
  haveI := essFiniteType_functionField (sX := g ≫ sB)
  have hfin : Algebra.trdeg k A.functionField < Cardinal.aleph0 :=
    trdeg_lt_aleph0 (K := k) (L := A.functionField)
  exact_mod_cast Cardinal.toNat_le_toNat h hfin

/-- A field extension of finite transcendence degree is algebraic over a subfield essentially of
finite type. -/
private theorem exists_essFiniteType_isAlgebraic (k : Type u) (K : Type u) [Field k] [Field K]
    [Algebra k K] [FinTrdeg k K] :
    ∃ (K0 : Type u) (_ : Field K0) (_ : Algebra k K0) (_ : Algebra K0 K)
      (_ : IsScalarTower k K0 K), Algebra.EssFiniteType k K0 ∧ Algebra.IsAlgebraic K0 K := by
  obtain ⟨K0, hK0fg, hK0alg⟩ := FinTrdeg.exists_fg_isAlgebraic k K
  exact ⟨K0, inferInstance, inferInstance, inferInstance, inferInstance,
    IntermediateField.essFiniteType_iff.mpr hK0fg, hK0alg⟩

/-- Let `K ⊆ L` be fields over a field `k` of characteristic zero, with `L` essentially of finite
type of transcendence degree `n`. If `K` has a nonzero `n`-canonical form, then `Ω^n_{K/k}` has a
generator pulling back to a generator of `Ω^n_{L/k}`; `K` need not be finitely generated. -/
private theorem exists_isPullbackGenerator_of_ne_zero {k : Type u} {K L : Type u} [Field k]
    [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Algebra.EssFiniteType k L] {n : ℕ}
    (hL : (Algebra.trdeg k L).toNat = n) {Ω : PluriForms k K n 1} (hΩ : Ω ≠ 0) :
    ∃ ω : ⋀[K]^n Ω[K⁄k], IsPullbackGenerator L ω := by
  classical
  have hnt : Nontrivial ↥(⋀[K]^n Ω[K⁄k]) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hΩ
    let e := PiTensorProduct.subsingletonEquiv (R := K) (0 : Fin 1)
      (s := fun _ : Fin 1 => ↥(⋀[K]^n Ω[K⁄k]))
    exact e.injective (Subsingleton.elim _ _)
  have hLfin : Algebra.trdeg k L < Cardinal.aleph0 := trdeg_lt_aleph0 k L
  have hKL : Algebra.trdeg k K ≤ Algebra.trdeg k L :=
    trdeg_le_of_injective (IsScalarTower.toAlgHom k K L) (RingHom.injective _)
  haveI : FinTrdeg k K := FinTrdeg.of_trdeg (lt_of_le_of_lt hKL hLfin)
  obtain ⟨K0, _, _, _, _, hK0ft, hK0alg⟩ := exists_essFiniteType_isAlgebraic k K
  haveI : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective
  haveI : Algebra.FormallyEtale K0 K := Algebra.FormallyEtale.of_isSeparable K0 K
  letI : Algebra K0 L := ((algebraMap K L).comp (algebraMap K0 K)).toAlgebra
  haveI : IsScalarTower K0 K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k K0 L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k L x = algebraMap K L (algebraMap K0 K (algebraMap k K0 x))
    rw [← IsScalarTower.algebraMap_apply k K0 K, ← IsScalarTower.algebraMap_apply k K L]
  have h0K : Algebra.trdeg k K0 = Algebra.trdeg k K := by
    have h1 := trdeg_add_eq k K0 (A := K)
    rw [(trdeg_eq_zero_iff (R := K0) (A := K)).mpr inferInstance, add_zero] at h1
    exact h1
  have h0L : Algebra.trdeg k K0 ≤ Algebra.trdeg k L := h0K ▸ hKL
  have hr0 : Algebra.trdeg k K0 < Cardinal.aleph0 := lt_of_le_of_lt h0L hLfin
  set r := (Algebra.trdeg k K0).toNat with hr
  have hrn : r ≤ n := hL ▸ Cardinal.toNat_le_toNat h0L hLfin
  have hfr : Module.finrank K0 Ω[K0⁄k] = r := finrank_kaehlerDifferential_eq_trdeg k K0
  have ibc := KaehlerDifferential.isBaseChange_of_formallyEtale k K0 K
  let b := Module.finBasis K0 Ω[K0⁄k]
  let b' := ibc.basis b
  have hnr : n ≤ r := by
    by_contra hlt
    rw [not_le] at hlt
    have hsub := exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (R := K) (fun i => b' i) b'.span_eq n (by simpa [hfr] using hlt)
    exact not_subsingleton _ hsub
  have hrn' : r = n := le_antisymm hrn hnr
  have hd : (Algebra.trdeg k K0).toNat = n := hrn'
  have hK0L : Algebra.trdeg k K0 = Algebra.trdeg k L := by
    have h1 := Cardinal.cast_toNat_of_lt_aleph0 hr0
    have h2 := Cardinal.cast_toNat_of_lt_aleph0 hLfin
    rw [← h1, ← h2, hd, hL]
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator (k := k) (K := K0) (K' := K) h0K hd
  obtain ⟨ω2, hω2⟩ := exists_isPullbackGenerator (k := k) (K := K0) (K' := L) hK0L hd
  have hωL : IsPullbackGenerator L ω1 :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω2 hω1.1 hω1.ne_zero
  refine ⟨topFormsMap k K0 K n ω1, hω1.2.1, ?_, ?_⟩
  · rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp]
    exact hωL.2.1
  · rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp]
    exact hωL.2.2

/-- The pull-back of a nonzero rational top form `Ω` of `X` along a dominant morphism `p : V ⟶ X`
from a variety of dimension `n` is nonzero. -/
private theorem pullback_ne_zero {k : Type u} [Field k] [CharZero k]
    {X V : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral V] {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) (p : V ⟶ X) [IsDominant p]
    [LocallyOfFiniteType (p ≫ sX)] (hVdim : topologicalKrullDim V = n) :
    pullbackRationalPluriForms sX p Ω ≠ 0 := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  haveI := essFiniteType_functionField (sX := p ≫ sX)
  have hL : (Algebra.trdeg k V.functionField).toNat = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := p ≫ sX) hVdim
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_ne_zero hL
    (Ω := (Ω : PluriForms k X.functionField n 1)) hΩ
  intro h0
  have h0' : pullbackFormsAlong hω 1 (Ω : PluriForms k X.functionField n 1) = 0 :=
    pullbackForms_eq hω 1 (Ω : PluriForms k X.functionField n 1) ▸ h0
  have h1 : algebraMap X.functionField V.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1).repr
        (Ω : PluriForms k X.functionField n 1) ()) = 0 := by
    rw [← repr_pullbackFormsAlong hω 1 (Ω : PluriForms k X.functionField n 1), h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hΩ
    ((map_eq_zero_iff (algebraMap X.functionField V.functionField)
      (algebraMap X.functionField V.functionField).injective).mp h1)

/-- The wide pullback over the empty family is the base. -/
private theorem isIso_widePullback_base_zero' {T : Scheme.{u}} {Z : Fin 0 → Scheme.{u}}
    (g : ∀ i, Z i ⟶ T) : IsIso (WidePullback.base g) :=
  ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
    refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
    simp, by simp⟩⟩

/-- An isomorphism of schemes is an isomorphism of the specialization orders. -/
private noncomputable def schemeOrderIso' {Z Y : Scheme.{u}} (e : Z ≅ Y) : Z ≃o Y where
  toEquiv := ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).toEquiv)
  map_rel_iff' := by
    intro a b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isInducing.specializes_iff

/-- The transport of a prime divisor along an isomorphism. -/
private noncomputable def primeDivisorMapIso' {Z Y : Scheme.{u}} (e : Z ≅ Y)
    (Q : Mori.PrimeDivisor Z) : Mori.PrimeDivisor Y :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e.hom Q.genericPoint)
    (by
      rw [show e.hom Q.genericPoint = schemeOrderIso' e Q.genericPoint from rfl,
        Order.coheight_orderIso, Q.coheight_genericPoint])

private theorem genericPoint_primeDivisorMapIso' {Z Y : Scheme.{u}} (e : Z ≅ Y)
    (Q : Mori.PrimeDivisor Z) :
    (primeDivisorMapIso' e Q).genericPoint = e.hom Q.genericPoint :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

/-- For `s = 0` the fibre power `V^{(0)}` is `T`, and `K^{(0)} + (h^{(0)})^* div_T(ω_T)` is the
`ℚ`-divisor of a canonical divisor of `V^{(0)}`. -/
private theorem zero_case {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] {n nT : ℕ}
    {Ω : RationalPluriForms sX n 1}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) (hωT0 : ωT ≠ 0) (hTdim : topologicalKrullDim T = nT)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] {h : V ⟶ T} [IsDominant h]
    [LocallyOfFinitePresentation h] 
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    [IsIntegral (widePullback T (fun _ : Fin 0 => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin 0 => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin 0 => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin 0 => V) (fun _ => h) : Scheme.{u})]
    [IsDominant (WidePullback.base (fun _ : Fin 0 => h))] :
    ∃ K : Divisor (widePullback T (fun _ : Fin 0 => V) (fun _ => h)),
      K.IsCanonicalDivisor (WidePullback.base (fun _ : Fin 0 => h) ≫ sT) (0 * (n - nT) + nT) ∧
        Divisor.toQDivisor K =
          fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h 0 +
            Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT
              (map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.base (fun _ : Fin 0 => h)) _)) := by
  classical
  haveI hiso : IsIso (WidePullback.base (fun _ : Fin 0 => h)) :=
    isIso_widePullback_base_zero' _
  set e := WidePullback.base (fun _ : Fin 0 => h) with he
  have hvT : AlgebraicGeometry.IsVariety k sT := hh.isSNCPair.isVariety
  haveI : IsSeparated sT := hvT.toIsSeparated
  haveI : QuasiCompact sT := hvT.toQuasiCompact
  haveI hvar0 : AlgebraicGeometry.IsVariety k (e ≫ sT) := ⟨⟩
  have hvar : IsNormalVariety k (e ≫ sT) := ⟨hvar0, inferInstance⟩
  have hn : topologicalKrullDim (widePullback T (fun _ : Fin 0 => V) (fun _ => h) : Scheme.{u}) =
      nT := by
    rw [(Scheme.homeoOfIso (asIso e)).isHomeomorph.topologicalKrullDim_eq, hTdim]
  obtain ⟨ω, hω⟩ := exists_toPluriForms_eq' (pullbackRationalPluriForms sT e ωT)
  have hΘ0 : pullbackRationalPluriForms sT e ωT ≠ 0 := pullback_ne_zero hωT0 e hn
  have hω0 : ω ≠ 0 := fun h0 => hΘ0 (by rw [← hω, h0]; exact toPluriForms_zero')
  have hcan : (divisorOfForm (ω.toPluriForms (e ≫ sT))).IsCanonicalDivisor (e ≫ sT) nT :=
    MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor (sX := e ≫ sT) hvar hn hω0
  have hbij : Function.Bijective (functionFieldMap e) :=
    functionFieldMap_bijective_of_isOpenImmersion e ⊤
      (by rw [TopologicalSpace.Opens.coe_top]; exact Set.univ_nonempty)
  have hd : letI := functionFieldAlgebra sT
      (Algebra.trdeg k T.functionField).toNat = nT :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hKeq : divisorOfForm (ω.toPluriForms (e ≫ sT)) =
      (divisorOfForm ωT).pullback hωT
        (map_componentGenericPoint_notMem_supp_of_isDominant e _) := by
    refine Finsupp.ext fun Q => ?_
    let P := primeDivisorMapIso' (asIso e) Q
    have heq : e Q.genericPoint = P.genericPoint :=
      (genericPoint_primeDivisorMapIso' (asIso e) Q).symm
    have h1 : Q.ordForm (pullbackRationalPluriForms sT e ωT) = P.ordForm ωT :=
      MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso e hbij hd Q P heq ωT
    obtain ⟨U, hU, ψ, hψ⟩ := hωT (e Q.genericPoint)
    have hpb := Divisor.isPullback_pullback hωT
      (map_componentGenericPoint_notMem_supp_of_isDominant e (divisorOfForm ωT))
    have hPU : P.genericPoint ∈ U := heq ▸ hU
    have h2 := hψ P ((P.genericPoint_mem_iff U).mp hPU)
    change (divisorOfForm (ω.toPluriForms (e ≫ sT))).coeff Q =
      ((divisorOfForm ωT).pullback hωT
        (map_componentGenericPoint_notMem_supp_of_isDominant e _)).coeff Q
    rw [Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' e hpb hψ Q hU,
      coeff_divisorOfForm, hω, h1,
      MMP.Positivity.ord_functionFieldMap_of_isIso e Q P heq,
      ← coeff_divisorOfForm, h2,
      Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
  have hrel : fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h 0 = 0 := by
    unfold fibrePowerRelativeCanonicalDivisor
    simp
  refine ⟨divisorOfForm (ω.toPluriForms (e ≫ sT)), ?_, ?_⟩
  · rw [zero_mul, zero_add]
    exact hcan
  · rw [hrel, zero_add, hKeq]

end PowerCanonicalAux

open PowerCanonicalAux

/-- **The canonical divisor of a fibre power.** Let `h : V ⟶ T` be weakly semistable with
respect to `Σ_T`, over an algebraically closed field `k` of characteristic zero, with
geometrically integral generic fibre; let `Ω ≠ 0` be a rational `n`-form on `X` and `p : V ⟶ X`
dominant with `p ≫ s_X = h ≫ s_T` and `dim V = n`, and let `ω_T ≠ 0` be a rational `n_T`-form on
`T` with `dim T = n_T`. Let `K^{(s)}` be the sum of the pull-backs to the factors of the fibre
power `V^{(s)}` of the relative canonical divisor `div_V(p^* Ω) - h^* div_T(ω_T)`. Then
`K^{(s)} + (h^{(s)})^* div_T(ω_T)` is the `ℚ`-divisor of a canonical divisor of `V^{(s)}`, which
has dimension `s (n - n_T) + n_T`. -/
@[mmp "lem_msp_power_canonical"]
public theorem IsWeaklySemistableWithReducedFibres.exists_isCanonicalDivisor_fibrePowerRelativeCanonicalDivisor_add_pullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] {n nT : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) (hωT0 : ωT ≠ 0) (hTdim : topologicalKrullDim T = nT)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] {h : V ⟶ T} [IsDominant h]
    [LocallyOfFinitePresentation h] (hp : p ≫ sX = h ≫ sT) (hVdim : topologicalKrullDim V = n)
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    (hη : GeometricallyIntegral (Scheme.Hom.fiberToSpecResidueField h (genericPoint T))) (s : ℕ)
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    ∃ K : Divisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      K.IsCanonicalDivisor (WidePullback.base (fun _ : Fin s => h) ≫ sT) (s * (n - nT) + nT) ∧
        Divisor.toQDivisor K =
          fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
            Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT
              (map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.base (fun _ : Fin s => h)) _)) := by
  classical
  have hLft : LocallyOfFiniteType (h ≫ sT) := by rw [← hp]; infer_instance
  have hnT : nT ≤ n := by
    have := PowerCanonicalAux.dim_le_of_isDominant_aux (sA := h ≫ sT) (sB := sT) h rfl
    rw [hTdim, hVdim] at this
    exact_mod_cast this
  obtain ⟨d, rfl⟩ : ∃ d, n = d + nT := ⟨n - nT, by omega⟩
  obtain ⟨ωT', rfl⟩ := exists_toPluriForms_eq' ωT
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact zero_case hωT hωT0 hTdim hh
  haveI : NeZero s := ⟨hs.ne'⟩
  obtain ⟨hvar, hdim, -, hgen⟩ :=
    IsWeaklySemistableWithReducedFibres.widePullback_isNormalVariety_topologicalKrullDim hh hη
      (m := nT) (d := d) hTdim hVdim s
  haveI : LocallyOfFiniteType (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
    hvar.1.toLocallyOfFiniteType
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      IsGenericPoint ξ Set.univ := ⟨_, genericPoint_spec _⟩
  haveI : ∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i) := fun i =>
    isDominant_of_isGenericPoint _ ((hgen ξ hξ).2 i)
  obtain ⟨ΩV, hΩVdiv, hΩV0⟩ := exists_topForm_divisor_eq (s1 := p ≫ sX) (s2 := h ≫ sT) hp
    (pullbackRationalPluriForms sX p Ω)
  have hΩV := hΩV0 (pullback_ne_zero hΩ p hVdim)
  have hωT0' : ωT' ≠ 0 := fun h0 => hωT0 (by rw [h0]; exact toPluriForms_zero')
  have hrel := IsWeaklySemistableWithReducedFibres.exists_mul_pullback_eq_and_coeff_eq_ord
    hTdim hVdim hh hΩV hωT0' hωT
  obtain ⟨θ, hθ⟩ := hrel.1
  have key := IsWeaklySemistableWithReducedFibres.divisorOfForm_widePullback_wedge_eq
    hTdim hVdim hh hη hΩV hωT0' hωT (θ := θ) hθ s
  obtain ⟨Θ, -, hΘ0, hΘdiv⟩ := key
  refine ⟨divisorOfForm (Θ.toPluriForms (WidePullback.base (fun _ : Fin s => h) ≫ sT)), ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    have hn : topologicalKrullDim (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) =
        ((s * d + nT : ℕ) : WithBot ℕ∞) := hdim
    have hc := MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor
      (sX := WidePullback.base (fun _ : Fin s => h) ≫ sT) hvar hn hΘ0
    exact hc
  · rw [hΘdiv]
    unfold fibrePowerRelativeCanonicalDivisor relativeCanonicalDivisor
    rw [hΩVdiv]

end MMP

end
