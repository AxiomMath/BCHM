module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverShrink

/-!
# Sub-lc pairs twisted by a pulled-back prime divisor on smaller opens

Let `f : X ⟶ Y` be a dominant morphism with `X` a normal variety over a perfect field `k`, let
`K` be a canonical divisor of `X`, `B` an `ℝ`-divisor on `X`, `P` a prime divisor of `Y` with
generic point `η_P`, and `t : ℝ`. Let `U' ⊆ U ⊆ Y` be opens with `η_P ∈ U'`, such that
`P_U = P|_U` is Cartier and `(X, B|_{f⁻¹(U)} + t f^*P_U)` is sub-lc over `U`. Then `P|_{U'}` is
Cartier, its pull-back `f^*(P|_{U'})` along `f⁻¹(U') ⟶ U'` is defined, and
`(X, B|_{f⁻¹(U')} + t f^*(P|_{U'}))` is sub-lc over `U'`.

## Main results

* `IsSubLcOver.exists_isPullback_of_le`: if `P|_U` is Cartier and `(X, B|_{f⁻¹(U)} + t f^*(P|_U))`
  is sub-lc over `U`, then for every open `U' ⊆ U` containing `η_P` the divisor `P|_{U'}` is
  Cartier with a pull-back `f^*(P|_{U'})`, and `(X, B|_{f⁻¹(U')} + t f^*(P|_{U'}))` is sub-lc over
  `U'`.

## Implementation notes

The Cartier divisor `P_U` with Weil divisor `P ∩ U` is the restriction `P|_U` of `P` (seen as
`Finsupp.single P 1`), required to be Cartier, and its restriction `P_U|_{U'}` is `P|_{U'}`. The
pull-back `f^*P_U` is any divisor `P'` on `f⁻¹(U)` that is a pull-back of `P|_U` along `f ∣_ U` in
the sense of `Mori.Divisor.IsPullback`; it is unique by `Mori.Divisor.IsPullback.eq`. The
conclusion asserts that `f⁻¹(U')` is non-empty, that `P|_{U'}` is Cartier, that `f ∣_ U'` maps the
generic points of the irreducible components of `f⁻¹(U')` outside the support of `P|_{U'}`, and
that `P|_{U'}` has a pull-back along `f ∣_ U'`. These all follow from dominance of `f`.

The base field is perfect so that log discrepancies over `f⁻¹(U)` and over `f⁻¹(U')` are
determined by the valuation and agree.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

section Aux

/-- The pulled-back local equation along a dominant morphism of integral schemes has order along
`E` equal to the order of its evaluation at the generic point. -/
private theorem ordUnit_pullbackComponent_eq_ord_evalFF {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} [IsDominant f] {C : Divisor X}
    {hC : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ C.supp}
    {U : X.Opens} {φ : (RationalFunctions X)ˣ} (hφ : C.IsLocalEquation U φ)
    (E : Mori.PrimeDivisor Y)
    (hE : (E.support ∩ f ⁻¹ᵁ U).Nonempty) (Z : irreducibleComponents X) :
    E.ordUnit (pullbackComponent f hC hφ E.component (E.map_componentGenericPoint_mem f hE)) =
      Y.ord (functionFieldMap f
        (MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions X))) E.genericPoint := by
  classical
  have hZp := E.map_componentGenericPoint_mem f hE
  have hW := MMP.Mori.mem_pointComponent (f (MMP.Mori.componentGenericPoint Y E.component))
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZp (hC _) hW
  rw [MMP.Mori.pullbackComponent_eq hC hφ hZp hW a ha]
  set u := Units.map (f.stalkMap (MMP.Mori.componentGenericPoint Y E.component)).hom.toMonoidHom a
  let ψ : (MMP.Mori.RationalFunctions Y)ˣ :=
    (MMP.Mori.RationalFunctions.unitsEquiv Y).symm (Function.update 1 E.component u)
  have hψZ : (ψ : MMP.Mori.RationalFunctions Y) E.component = u := by
    simp [ψ, MMP.Mori.RationalFunctions.unitsEquiv]
  have h1 : E.ordUnit u = E.ord ψ := by
    rw [MMP.Mori.PrimeDivisor.ord_eq_ordUnit]
    congr 1
    exact (Units.ext hψZ).symm
  rw [h1, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  congr 1
  obtain rfl : Z = MMP.Mori.pointComponent (f (MMP.Mori.componentGenericPoint Y E.component)) :=
    Subsingleton.elim (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents) _ _
  change (Y.presheaf.stalkSpecializes _).hom ((ψ : MMP.Mori.RationalFunctions Y) E.component) =
    functionFieldMap f ((X.presheaf.stalkSpecializes _).hom
      ((φ : MMP.Mori.RationalFunctions X) _))
  rw [hψZ, ← ha]
  change _ = functionFieldMap f ((MMP.Mori.stalkToRationalFunctions X hW ≫
    X.presheaf.stalkSpecializes _).hom a)
  rw [MMP.Mori.stalkToRationalFunctions, TopCat.Presheaf.stalkSpecializes_comp]
  exact (MMP.Mori.functionFieldMap_algebraMap_stalk f
    (MMP.Mori.componentGenericPoint Y E.component) a.val).symm

/-- The pull-back of a Cartier divisor along a dominant open immersion is its restriction, with no
compactness assumption on the source. -/
private theorem isPullback_comapDomain' {Y W : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (j : W ⟶ Y) [IsOpenImmersion j] [IsDominant j] {D : Divisor Y} (hD : D.IsCartier) :
    D.IsPullback j (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp j D)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) D
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor W) := by
  refine Divisor.IsPullback.of_forall_exists fun E => ?_
  obtain ⟨V, hV, φ, hφ⟩ := hD (j E.genericPoint)
  have hE : (E.support ∩ j ⁻¹ᵁ V).Nonempty := (E.genericPoint_mem_iff _).mp hV
  refine ⟨V, φ, hφ, hE, ?_⟩
  rw [ordUnit_pullbackComponent_eq_ord_evalFF hφ E hE (MMP.Mori.pointComponent (j E.genericPoint)),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E (OpenWeilRestriction.primeDivisorMap j E)
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]
  change D.coeff (OpenWeilRestriction.primeDivisorMap j E) = _
  set P : MMP.Mori.PrimeDivisor Y := OpenWeilRestriction.primeDivisorMap j E
  have hPV : P.genericPoint ∈ V := by
    convert hV using 1
    exact OpenWeilRestriction.genericPoint_primeDivisorMap j E
  rw [hφ P ((P.genericPoint_mem_iff V).mp hPV), MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  have hZ : P.component = MMP.Mori.pointComponent (j E.genericPoint) := Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := Y)) _ _
  rw [hZ]

/-- Restricting a divisor with coefficients to a smaller open is restricting along the
inclusion. -/
private theorem restrictOpen_eq_comapLE' {Y : Scheme.{u}} {R : Type*} [Zero R]
    (D : DivisorWithCoeffs R Y) {A B : Y.Opens} (h : A ≤ B) :
    DivisorWithCoeffs.restrictOpen A D = comapLE h (DivisorWithCoeffs.restrictOpen B D) := by
  refine Finsupp.ext fun W' => ?_
  change D (OpenWeilRestriction.primeDivisorMap A.ι W') =
    D (OpenWeilRestriction.primeDivisorMap B.ι
      (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h) W'))
  rw [← pdm_comp]
  exact congrArg D (pdm_congr (by rw [Scheme.homOfLE_ι]) W')

/-- Comparison of the pull-backs of `L` and of its restriction to a smaller open, without
compactness assumptions. -/
private theorem coeff_eq_of_isPullback_restrict' {X Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ X) [IsDominant g] {A B : X.Opens} (h : A ≤ B) [Nonempty A] [Nonempty B]
    [Nonempty (g ⁻¹ᵁ A)]
    {L : Divisor B} (hL : L.IsCartier)
    {hQB : ∀ W : irreducibleComponents (g ⁻¹ᵁ B), (g ∣_ B) (componentGenericPoint _ W) ∉
      DivisorWithCoeffs.supp L}
    {Q : Divisor (g ⁻¹ᵁ B)} (hQ : Divisor.IsPullback (g ∣_ B) L hQB Q)
    {hQA : ∀ W : irreducibleComponents (g ⁻¹ᵁ A), (g ∣_ A) (componentGenericPoint _ W) ∉
      DivisorWithCoeffs.supp (comapLE h L)}
    {QA : Divisor (g ⁻¹ᵁ A)}
    (hQA' : Divisor.IsPullback (g ∣_ A) (comapLE h L) hQA QA)
    (EA : Mori.PrimeDivisor (g ⁻¹ᵁ A)) (EB : Mori.PrimeDivisor (g ⁻¹ᵁ B))
    (hE : OpenWeilRestriction.primeDivisorMap (Z.homOfLE (g.preimage_mono h)) EA = EB) :
    QA.coeff EA = Q.coeff EB := by
  haveI : Nonempty (g ⁻¹ᵁ B) := ⟨EB.genericPoint⟩
  haveI : IsDominant (X.homOfLE h) := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (Z.homOfLE (g.preimage_mono h)) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (g ∣_ A) := isDominant_morphismRestrict g A
  haveI : IsDominant (g ∣_ B) := isDominant_morphismRestrict g B
  have hP1 := isPullback_comapDomain' (X.homOfLE h) hL
  have hT := Divisor.IsPullback.comp hL hP1 hQA'
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hQc := hQ.isCartier hL
  have hR := isPullback_comapDomain' (Z.homOfLE (g.preimage_mono h)) hQc
  have hT' := Divisor.IsPullback.comp hL hQ hR
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hT'' := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom
    (homOfLE_comp_morphismRestrict g h)
    (hB' := fun W => map_componentGenericPoint_notMem_supp_of_isDominant _ L W) hT'
  have e := Divisor.IsPullback.eq hL hT hT''
  rw [e]
  change Q.coeff (OpenWeilRestriction.primeDivisorMap (Z.homOfLE (g.preimage_mono h)) EA) = _
  rw [hE]

end Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be dominant, `P` a prime divisor of `Y`, `U' ≤ U` opens of `Y` with the
generic point of `P` in `U'`, `P|_U` Cartier with pull-back `P'` along `f ∣_ U`, and
`(X, B|_{f⁻¹(U)} + t P')` sub-lc over `U`. Then `f⁻¹(U')` is non-empty, `P|_{U'}` is Cartier and
has a pull-back `P''` along `f ∣_ U'`, and `(X, B|_{f⁻¹(U')} + t P'')` is sub-lc over `U'`. -/
@[mmp "lem_cbf_threshold_local_witness_shrink"]
public theorem IsSubLcOver.exists_isPullback_of_le [PerfectField k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsDominant f] (n : ℕ) (K : Divisor X)
    (B : RDivisor X) (P : Mori.PrimeDivisor Y) (t : ℝ) {U U' : Y.Opens} (hU'U : U' ≤ U)
    (hP : P.genericPoint ∈ U') [Nonempty (f ⁻¹ᵁ U)]
    (hC : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
      (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (P' : Divisor (f ⁻¹ᵁ U))
    (hP' : Divisor.IsPullback (f ∣_ U)
      (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P')
    (h : IsSubLcOver sX f U n K (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) :
    ∃ (_ : Nonempty (f ⁻¹ᵁ U'))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y)))
      (hB' : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U'),
        (f ∣_ U') (componentGenericPoint (f ⁻¹ᵁ U') Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y)))
      (P'' : Divisor (f ⁻¹ᵁ U')),
        Divisor.IsPullback (f ∣_ U')
          (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y)) hB' P'' ∧
          IsSubLcOver sX f U' n K (B.restrictOpen (f ⁻¹ᵁ U') + t • Divisor.toRDivisor P'') := by
  haveI : IsIntegral Y := by
    haveI : IsReduced Y := by infer_instance
    have h1 := (IrreducibleSpace.isIrreducible_univ X).image f.base f.continuous.continuousOn
    have h2 := h1.closure
    rw [Set.image_univ, f.denseRange.closure_range] at h2
    haveI : IrreducibleSpace Y := (irreducibleSpace_def Y).mpr h2
    exact isIntegral_of_irreducibleSpace_of_isReduced Y
  haveI hnU' : Nonempty U' := ⟨⟨_, hP⟩⟩
  haveI hnU : Nonempty U := ⟨⟨_, hU'U hP⟩⟩
  obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open U'.isOpen ⟨_, hP⟩
  haveI hne : Nonempty (f ⁻¹ᵁ U') := ⟨⟨x, hx⟩⟩
  have h' : f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U := f.preimage_mono hU'U
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U') :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : IsDominant (Y.homOfLE hU'U) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (f ∣_ U') := isDominant_morphismRestrict f U'
  have hCe : DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y) =
      comapLE hU'U (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) :=
    restrictOpen_eq_comapLE' _ hU'U
  have hC' : Divisor.IsCartier
      (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y)) := by
    rw [hCe]
    exact isCartier_comapDomain (Y.homOfLE hU'U) hC
  have hB' : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U'),
      (f ∣_ U') (componentGenericPoint (f ⁻¹ᵁ U') Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen U' (Finsupp.single P 1 : Divisor Y)) :=
    fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z
  obtain ⟨QA, hQA⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (f ∣_ U') hC'
  have hQAeq : QA = comapLE h' P' := by
    ext EA
    change QA.coeff EA =
      P'.coeff (OpenWeilRestriction.primeDivisorMap (X.homOfLE h') EA)
    exact coeff_eq_of_isPullback_restrict' f hU'U hC hP'
      (hQA := fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)
      (Divisor.IsPullback.of_eq hCe hQA
        (hB₂ := fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)) EA _ rfl
  have hD : comapLE h' (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U) B + t • Divisor.toRDivisor P') =
      DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U') B + t • Divisor.toRDivisor QA := by
    rw [hQAeq, restrictOpen_eq_comapLE' B h']
    ext E
    simp only [comapLE, DivisorWithCoeffs.coeff_apply, Finsupp.comapDomain_apply,
      Finsupp.add_apply, Finsupp.smul_apply, Divisor.coeff_toRDivisor, smul_eq_mul]
    rfl
  refine ⟨hne, hC', hB', QA, hQA, ?_⟩
  rw [← hD]
  exact IsSubLcOver.restrict_of_le hU'U h

end MMP.Flips
