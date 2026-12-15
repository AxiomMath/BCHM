module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.SmallestRationalAffineHull
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelAffineBase
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
import all MMP.AlgebraicGeometry.MMP.MinimalModel.FixedPartUniformity
import all MMP.AlgebraicGeometry.MMP.BasepointFree.UniformRelativeFreeness
import all MMP.AlgebraicGeometry.MMP.Threefold.BigBoundaryModelFixedParts

/-!
# Fixed parts along the smallest rational affine hull

Let `T` be a normal affine variety over `ℂ`, `S` a `ℚ`-factorial normal variety of dimension
`d ≥ 1`, `f : S ⟶ T` a projective birational morphism, `K_S` a canonical divisor and `(S, Θ)` a klt
pair. If log terminal models exist in dimension `d`, in the sense of
`BCHM.ExistenceOfLogTerminalModels`, then there are `ε > 0` and an integer `r ≥ 1` such that for
every klt boundary `Φ` in the smallest rational affine hull `W(Θ)` with every coefficient within
`ε` of that of `Θ`, every `k ≥ 1` and every Cartier divisor `D` with `(k / r) (K_S + Φ) = D`, the
space `H⁰(S, 𝒪_S(rD))` is nonzero and every prime divisor of positive relative fixed multiplicity
of `rD` over `T` lies in the relative divisorial stable base locus of `K_S + Θ`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_fixedPart_subset_stableBase`: the fixed parts of
  `rD` near `Θ` in `W(Θ)` lie in the relative divisorial stable base locus of `K_S + Θ`.

## Implementation notes

The pair `(S, Θ)` being klt is `Flips.IsKawamataLogTerminal sS d K Θ`, as in
`BCHM.ExistenceOfLogTerminalModels`; this contains that `S` is a normal variety, that `Θ` is a
boundary (in particular `Θ ≥ 0`), that `K` is a canonical divisor and that `dim S = d`. The same
predicate for `Φ` contains `Φ ≥ 0`, so effectivity of `Φ` is not a separate hypothesis.

The norm `‖Φ - Θ‖` is the maximum norm of the coefficients; since `Φ - Θ` has finite support,
`‖Φ - Θ‖ < ε` is the condition `|Φ_P - Θ_P| < ε` for every prime divisor `P`. Nonvanishing of
`H⁰(S, 𝒪_S(rD))` is the statement that the submodule `𝒪_S(rD)(S)` of rational functions is nonzero.
Projectivity of `f` is `IsGrothendieckProjective`, which is implied by H-projectivity.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Filter Topology

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Fourfold

open MMP.Mori

/-- Fixed parts on a common model from a rational affine family whose `K_Y + Γ_t` lies, for `t`
near `δ` in the smallest rational affine hull of `δ`, in the cone spanned by finitely many Cartier
divisors with relatively free multiples. -/
private theorem fixedParts_of_cone
    {X Y T Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sT : T ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsIntegral Y] [IsIntegral T]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace X] [CompactSpace Y] [CompactSpace T]
    (hXQ : IsQFactorial sX) (hYQ : IsQFactorial sY) (hT : IsNormalVariety ℂ sT)
    (hZ : Mori.IsVariety ℂ sZ) (fX : X ⟶ Z) (fY : Y ⟶ Z) (hfX : fX ≫ sZ = sX)
    (hfY : fY ≫ sZ = sY) (φ : X.RationalMap Y) (p : T ⟶ X) (q : T ⟶ Y) [IsProper p]
    [IsProper q] (hp : IsBirationalMorphism p) (hq : IsBirationalMorphism q)
    (hpX : p ≫ sX = sT) (hqY : q ≫ sY = sT) (hZc : p ≫ fX = q ≫ fY)
    {s : ℕ} (D : (Fin s → ℝ) → RDivisor X) {n : ℕ} (PX : Fin n → Mori.PrimeDivisor X)
    (a : Fin n → (Fin s → ℚ) × ℚ) (hDcoeff : ∀ t i, (D t).coeff (PX i) = ratAffineForm (a i) t)
    (hDsupp : ∀ t, ↑(D t).support ⊆ Set.range PX)
    (KY : Divisor Y)
    (Γ : (Fin s → ℝ) → RDivisor Y) {n' : ℕ} (PY : Fin n' → Mori.PrimeDivisor Y)
    (b : Fin n' → (Fin s → ℚ) × ℚ) (hΓcoeff : ∀ t i, (Γ t).coeff (PY i) = ratAffineForm (b i) t)
    (hΓsupp : ∀ t, ↑(Γ t).support ⊆ Set.range PY)
    (hD' : ∀ t, RationalMap.transformDivisor φ (D t) = Divisor.toRDivisor KY + Γ t)
    (P Q : (Fin s → ℝ) → RDivisor T)
    (hP : ∀ t, MMP.Flips.IsRCartierPullback p (D t) (P t))
    (hQ : ∀ t, MMP.Flips.IsRCartierPullback q (Divisor.toRDivisor KY + Γ t) (Q t))
    (hqE : ∀ t, RationalMap.transformDivisor (X := T) q.toRationalMap (P t - Q t) = 0)
    {δ : Fin s → ℝ} (hEδ : 0 ≤ P δ - Q δ)
    {ι : Type} [Fintype ι] (H : ι → Divisor Y) (hHc : ∀ i, (H i).IsCartier)
    (hHfree : ∀ i, ∃ m : ℕ, 0 < m ∧ IsRelativelyFreeDivisor fY ((m : ℤ) • H i))
    (hcone : ∀ᶠ t in 𝓝[(rationalAffineHull δ : Set (Fin s → ℝ))] δ,
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
        Divisor.toRDivisor KY + Γ t = ∑ i, c i • Divisor.toRDivisor (H i)) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ t in 𝓝[(rationalAffineHull δ : Set (Fin s → ℝ))] δ,
      ∀ k : ℕ, 0 < k → ∀ C : Divisor X, C.IsCartier →
        Divisor.toRDivisor ((r : ℤ) • C) = (k : ℝ) • D t →
          ∀ F : Mori.PrimeDivisor X, 0 < relativeFixedMultiplicity fX ((r : ℤ) • C) F →
            IsInRelativeDivisorialStableBase fX (D δ) F := by
  classical
  have hX : IsNormalVariety ℂ sX := hXQ.1
  have hY : IsNormalVariety ℂ sY := hYQ.1
  have := hp.isDominant
  have := hq.isDominant
  have hTX : IsNormalVariety ℂ (p ≫ sX) := hpX ▸ hT
  have hDfam : IsRatAffineFamily D := isRatAffineFamily_of_coeff D PX a hDcoeff hDsupp
  have hΓfam : IsRatAffineFamily Γ := isRatAffineFamily_of_coeff Γ PY b hΓcoeff hΓsupp
  have hD'fam : IsRatAffineFamily (fun t => Divisor.toRDivisor KY + Γ t) := hΓfam.const_add KY
  obtain ⟨GP, hGPfam, hGP⟩ := hDfam.exists_isRCartierPullback hXQ.2 p
  obtain ⟨GQ, hGQfam, hGQ⟩ := hD'fam.exists_isRCartierPullback hYQ.2 q
  have hPV : ∀ t, P t = GP t := fun t => MMP.Flips.IsRCartierPullback.eq p (hP t) (hGP t)
  have hQV : ∀ t, Q t = GQ t := fun t => MMP.Flips.IsRCartierPullback.eq q (hQ t) (hGQ t)
  have hEδ' : 0 ≤ GP δ - GQ δ := by simpa only [← hPV δ, ← hQV δ] using hEδ
  obtain ⟨-, hEev⟩ := (hGPfam.sub hGQfam).eventually_nonneg (V := Set.univ) ⟨∅, by simp⟩
    (Set.mem_univ δ) hEδ'
  obtain ⟨SY, hSY⟩ := hD'fam.exists_finset
  let PH : Finset (Mori.PrimeDivisor Y) := SY ∪ Finset.univ.biUnion fun i => (H i).support
  obtain ⟨bb, hbb, hfreecone⟩ := exists_pos_isRelativelyFreeDivisor_nsmul_of_mem_cone hY hZ fY
    hfY H hHc hHfree PH fun i => (Finset.subset_biUnion_of_mem (fun i => (H i).support)
      (Finset.mem_univ i)).trans Finset.subset_union_right
  obtain ⟨e, he, hecart⟩ := exists_zsmul_isCartier hYQ.2 PH
  refine ⟨e * bb, Nat.mul_pos he hbb, ?_⟩
  filter_upwards [hEev, hcone] with t ⟨hEt0, hEtsupp⟩ ⟨c, hc0, hcsum⟩ k hk C hC hCk F hF
  set C' : Divisor Y := RationalMap.transformDivisor φ C with hC'def
  have hC'k : Divisor.toRDivisor (((e * bb : ℕ) : ℤ) • C') =
      (k : ℝ) • (Divisor.toRDivisor KY + Γ t) := by
    rw [map_zsmul, hC'def, toRDivisor_transformDivisor, ← map_zsmul, ← map_zsmul, hCk,
      transformDivisor_smul, hD' t]
  have hC'supp : C'.support ⊆ SY :=
    support_subset_of_toRDivisor_zsmul_eq (Nat.mul_pos he hbb).ne' _ hC'k (hSY t)
  have hC'PH : C'.support ⊆ PH := hC'supp.trans Finset.subset_union_left
  have hCe : ((e : ℤ) • C').IsCartier := hecart C' hC'PH
  have hfreeY : IsRelativelyFreeDivisor fY (((e * bb : ℕ) : ℤ) • C') := by
    have hbb' : (bb : ℝ) ≠ 0 := by exact_mod_cast hbb.ne'
    have hsub : ((e : ℤ) • C').support ⊆ C'.support := fun x hx => by
      rw [Finsupp.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      rw [Finsupp.smul_apply, h0, smul_zero]
    have hsupp : ((e : ℤ) • C').support ⊆ PH := hsub.trans hC'PH
    have hcomb : Divisor.toRDivisor ((e : ℤ) • C') =
        ∑ i, ((k : ℝ) / bb * c i) • Divisor.toRDivisor (H i) := by
      have hz : ∀ n : ℤ, Divisor.toRDivisor (n • C') = (n : ℝ) • Divisor.toRDivisor C' :=
        fun n => by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      have h1 : Divisor.toRDivisor ((e : ℤ) • C') =
          ((k : ℝ) / bb) • (Divisor.toRDivisor KY + Γ t) := by
        have h3 := hC'k
        rw [hz] at h3
        have h4 : ((k : ℝ) / bb) • (Divisor.toRDivisor KY + Γ t) =
            (1 / (bb : ℝ)) • ((k : ℝ) • (Divisor.toRDivisor KY + Γ t)) := by
          rw [smul_smul]; congr 1; ring
        rw [hz, h4, ← h3, smul_smul]
        congr 1
        push_cast
        field_simp
      rw [h1, hcsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have := hfreecone ((e : ℤ) • C') hCe hsupp
      ⟨fun i => (k : ℝ) / bb * c i, fun i => mul_nonneg (by positivity) (hc0 i), hcomb⟩
    rwa [smul_smul, show ((bb : ℤ) * e) = ((e * bb : ℕ) : ℤ) by push_cast; ring] at this
  have hDY : (((e * bb : ℕ) : ℤ) • C').IsCartier := by
    rw [show (((e * bb : ℕ) : ℤ) • C') = (bb : ℤ) • ((e : ℤ) • C') by
      rw [smul_smul]; push_cast; ring_nf]
    exact hCe.zsmul _
  have hpos := pos_transformDivisor_of_pos_relativeFixedMultiplicity hX hY hT hZ p q fX fY hp
    hq hpX hqY hfX hfY hZc (hP t) (hQ t) (by rw [hPV t, hQV t]; exact hEt0)
    (hqE t) (by exact_mod_cast hk) (hC.zsmul _) hCk hDY hC'k hfreeY hF
  obtain ⟨G', -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hTX hp F
  refine isInRelativeDivisorialStableBase_of_pos_transformDivisor hX hY hT p q fX fY hp hq hpX
    hqY hZc (hP δ) (hQ δ) (add_sub_cancel _ _).symm (hqE δ) F ?_
  rw [DivisorWithCoeffs.coeff, htr, hPV δ, hQV δ]
  rw [DivisorWithCoeffs.coeff, htr, hPV t, hQV t] at hpos
  have hmem : G' ∈ (GP δ - GQ δ).support := hEtsupp ▸ Finsupp.mem_support_iff.2 hpos.ne'
  exact (hEδ' G').lt_of_ne (Finsupp.mem_support_iff.1 hmem).symm

end MMP.Fourfold

namespace MMP.BCHM.ExistenceOfLogTerminalModels

open MMP.Mori MMP.Flips MMP.Fourfold

section Sections

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- A separated birational morphism of integral schemes does not map the generic point of a prime
divisor to the generic point of the target. -/
private theorem apply_genericPoint_ne_genericPoint {f : X ⟶ Y} [IsSeparated f]
    (hf : IsBirationalMorphism f) (P : MMP.Mori.PrimeDivisor X) :
    f P.genericPoint ≠ genericPoint Y := by
  intro h
  have := hf.isDominant
  have h₂ : f (genericPoint X) = genericPoint Y :=
    MMP.Positivity.map_genericPoint_eq_of_isDominant f
  have : ValuationRing (Y.presheaf.stalk (genericPoint Y)) :=
    inferInstanceAs (ValuationRing Y.functionField)
  have hP : P.genericPoint = genericPoint X :=
    MMP.Fourfold.eq_of_map_eq_of_valuationRing hf.functionFieldMap_bijective h h₂
  have h1 := P.coheight_genericPoint
  rw [hP] at h1
  have : IsMax (genericPoint X) := fun y _ => genericPoint_specializes y
  rw [Order.coheight_eq_zero.mpr this] at h1
  simp at h1

/-- On an integral affine scheme, finitely many points other than the generic point lie outside
a basic open containing the generic point. -/
private theorem exists_basicOpen_genericPoint_mem [IsAffine Y] (s : Finset Y)
    (hs : ∀ y ∈ s, y ≠ genericPoint Y) :
    ∃ a : Γ(Y, ⊤), genericPoint Y ∈ Y.basicOpen a ∧ ∀ y ∈ s, y ∉ Y.basicOpen a := by
  let Z : Set Y := ⋃ y ∈ s, closure {y}
  have hZ : IsClosed Z := isClosed_biUnion_finset fun y _ => isClosed_closure
  have hηZ : genericPoint Y ∉ Z := by
    simp only [Z, Set.mem_iUnion, not_exists]
    intro y hy hη
    exact hs y hy ((specializes_iff_mem_closure.mpr hη).antisymm
      (genericPoint_specializes y)).eq
  let V : Y.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  obtain ⟨a, haV, ha⟩ := (isAffineOpen_top Y).exists_basicOpen_le
    (V := V) ⟨genericPoint Y, hηZ⟩ trivial
  refine ⟨a, ha, fun y hy hya => haV hya ?_⟩
  exact Set.mem_biUnion hy (subset_closure rfl)

variable [IsLocallyNoetherian X] [IsNormal X]

/-- A nonzero, non-unit element of the local ring along a prime divisor has order at least one
there. -/
private theorem ordGE_one_toComponent (E : MMP.Mori.PrimeDivisor X) {a : E.localRing}
    (ha : a ∈ IsLocalRing.maximalIdeal E.localRing) :
    E.OrdGE 1 (E.toComponent.hom a) := by
  have := E.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E.localRing
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at ha
  obtain ⟨c, rfl⟩ := ha
  have h1 : E.OrdGE 1 (E.toComponent.hom ϖ) :=
    Or.inr (E.valuation_toComponent_of_irreducible hϖ).ge
  have h0 : E.OrdGE 0 (E.toComponent.hom c) := by
    by_cases hc : c = 0
    · rw [hc, map_zero]; exact MMP.Mori.PrimeDivisor.OrdGE.zero 0
    · exact Or.inr (by rw [WithZero.exp_zero]; exact E.one_le_valuation_toComponent hc)
  have := h0.mul h1
  rwa [zero_add, ← map_mul] at this

/-- Over an integral affine base, every Weil divisor on the source of a separated birational
morphism has a nonzero global section: a high power of the pull-back of a regular function
vanishing at the images of the generic points of its support. -/
private theorem exists_ne_zero_mem_divisorialSubmodule_top [IsAffine Y] {f : X ⟶ Y}
    [IsSeparated f] (hf : IsBirationalMorphism f) (D : Divisor X) :
    ∃ φ ∈ D.divisorialSubmodule ⊤, φ ≠ 0 := by
  classical
  obtain ⟨a, haη, has⟩ := exists_basicOpen_genericPoint_mem (D.support.image fun P =>
    f P.genericPoint) (by
      simp only [Finset.mem_image]
      rintro _ ⟨P, -, rfl⟩
      exact apply_genericPoint_ne_genericPoint hf P)
  have := hf.isDominant
  let b : Γ(X, ⊤) := f.appTop a
  have hb : ∀ x : X, x ∈ X.basicOpen b ↔ f x ∈ Y.basicOpen a := fun x => by
    rw [← Scheme.preimage_basicOpen_top]; rfl
  let N : ℕ := ∑ P ∈ D.support, (D.coeff P).natAbs
  refine ⟨algebraMap Γ(X, ⊤) _ (b ^ N), fun E hE => ?_, fun h0 => ?_⟩
  · by_cases hED : E ∈ D.support
    · have hgerm : (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) (b ^ N))
          ⟨E.component, E.componentGenericPoint_mem_of_nonempty hE⟩ =
          E.toComponent.hom (X.presheaf.germ ⊤ E.genericPoint trivial (b ^ N)) :=
        (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf
          (show E.genericPoint ∈ (⊤ : X.Opens) from trivial) E.specializes_genericPoint
          (b ^ N)).symm
      rw [hgerm]
      have hmem : X.presheaf.germ ⊤ E.genericPoint trivial b ∈
          IsLocalRing.maximalIdeal E.localRing := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact has _ (Finset.mem_image_of_mem _ hED)
          ((hb _).mp ((X.mem_basicOpen b _ trivial).mpr hu))
      have h1 := (ordGE_one_toComponent E hmem).pow N
      rw [← map_pow, ← map_pow] at h1
      refine h1.mono ?_
      have h2 : -D.coeff E ≤ ((D.coeff E).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact neg_le_abs _
      have h3 : (D.coeff E).natAbs ≤ N :=
        Finset.single_le_sum (f := fun P => (D.coeff P).natAbs) (fun _ _ => Nat.zero_le _) hED
      have h4 : ((D.coeff E).natAbs : ℤ) ≤ N := by exact_mod_cast h3
      linarith
    · have h := MMP.Mori.Divisor.isDivisorialSection_algebraMap (D := (0 : Divisor X)) le_rfl
        (U := ⊤) (b ^ N) E hE
      have hDE : D.coeff E = 0 := Finsupp.notMem_support_iff.mp hED
      have h0 : (0 : Divisor X).coeff E = 0 := rfl
      rw [hDE]
      rw [h0] at h
      exact h
  · obtain ⟨Z, -⟩ := MMP.Mori.exists_mem_irreducibleComponents (genericPoint X)
    have hZU : componentGenericPoint X Z ∈ (⊤ : X.Opens) := trivial
    have h := congrFun h0 ⟨Z, hZU⟩
    change X.presheaf.germ ⊤ _ hZU (b ^ N) = 0 at h
    have hZ1 : Z.1 = Set.univ := by
      have h' : Z.1 ∈ ({Set.univ} : Set (Set X)) :=
        (irreducibleComponents_eq_singleton (X := X)) ▸ Z.2
      exact h'
    have hgp := isGenericPoint_componentGenericPoint X Z
    rw [hZ1] at hgp
    have hZη : componentGenericPoint X Z = genericPoint X := hgp.eq (genericPoint_spec X)
    have hmem : componentGenericPoint X Z ∈ X.basicOpen b := by
      rw [hb, hZη, MMP.Positivity.map_genericPoint_eq_of_isDominant f]
      exact haη
    have hu := ((X.mem_basicOpen b _ hZU).mp hmem).pow N
    rw [← map_pow, h] at hu
    exact not_isUnit_zero hu

end Sections

open MMP.FourfoldProofs.FourfoldProjectiveThreefoldF3Proof

/-- **Fixed parts along the smallest rational affine hull.** If the existence of log terminal
models holds in dimension `d ≥ 1`, `T` is a normal affine variety, `S` is a `ℚ`-factorial normal
variety, `f : S ⟶ T` is a projective birational morphism and `(S, Θ)` is klt for the canonical
divisor `K` (so `dim S = d`), then there are `ε > 0` and `r ≥ 1` such that for every klt boundary
`Φ ∈ W(Θ)` with `|Φ_P - Θ_P| < ε` for all `P`, every `k ≥ 1` and every Cartier divisor `D` with
`(k / r) (K + Φ) = D`, the module `H⁰(S, 𝒪_S(rD))` is nonzero and every prime divisor of positive
relative fixed multiplicity of `rD` over `T` lies in the relative divisorial stable base locus of
`K + Θ` for `f`. -/
@[mmp "lem_bqp_mmp_f_fixed"]
public theorem exists_fixedPart_subset_stableBase {d : ℕ} (hC : ExistenceOfLogTerminalModels d)
    (hd : 1 ≤ d)
    {S : Scheme.{0}} [IsIntegral S] [CompactSpace S] [IsLocallyNoetherian S] [IsNormal S]
    {sS : S ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} (hT : IsNormalVariety ℂ sT) [IsAffine T]
    {f : S ⟶ T} (hfs : f ≫ sT = sS) (hfp : IsGrothendieckProjective f)
    (hfb : IsBirationalMorphism f)
    {K : Divisor S} {Θ : RDivisor S} (hΘ : IsKawamataLogTerminal sS d K Θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, 0 < r ∧
      ∀ Φ ∈ RDivisor.smallestRationalAffineHull Θ, IsKawamataLogTerminal sS d K Φ →
        (∀ P, |Φ.coeff P - Θ.coeff P| < ε) →
        ∀ k : ℕ, 0 < k → ∀ D : Divisor S, D.IsCartier →
          ((k : ℝ) / r) • (Divisor.toRDivisor K + Φ) = Divisor.toRDivisor D →
          ((r : ℤ) • D).divisorialSubmodule ⊤ ≠ ⊥ ∧
            ∀ G : MMP.Mori.PrimeDivisor S, 0 < relativeFixedMultiplicity f ((r : ℤ) • D) G →
              IsInRelativeDivisorialStableBase f (Divisor.toRDivisor K + Θ) G := by
  classical
  obtain ⟨Y, hYln, hYn, sY, fY, μ, hfYs, hltm, N, Γm, m, -, hM, ε₀, hε₀, hhull⟩ :=
    exists_isLogTerminalModel_convexHull_of_isAffine hC sT hT sS hSQ f hfp hfb hfs K Θ hΘ
  haveI := hYln
  haveI := hYn
  have hYq := hltm.isQuasiProjectiveVariety_target
  have hYQ := hltm.isQFactorial_target
  have hYv : Mori.IsVariety ℂ sY := hYq.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hX : IsNormalVariety ℂ sS := hSQ.1
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, hYn⟩
  have hnp := hltm.isNegative
  have hbc := hnp.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD, h1, h2, h3, -, -⟩ := hnp.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hWp : IsNormalVariety ℂ (p ≫ sS) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sS)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsProper f := hbc.isGrothendieckProjective.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (S ↘ ⊤_ Scheme) := MMP.Fourfold.isSeparated_toTerminal_of_isNormalVariety hX
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) :=
    MMP.Fourfold.isSeparated_toTerminal_of_isNormalVariety hYnv
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  obtain ⟨hinvmap, hinv, hcompq⟩ := hres.exists_isInverse_compHom
  have hZc : p ≫ f = q ≫ fY := hres.comp_eq_comp_of_isOver hbc.isOver
  haveI : IsIntegral T := hT.1.toIsIntegral
  have hΘ0 : 0 ≤ Θ := fun P => (hΘ.1.isBoundary P).1
  let Sset : Finset (Mori.PrimeDivisor S) := K.support ∪ Θ.support
  let ee := Sset.equivFin
  let PX : Fin Sset.card → Mori.PrimeDivisor S := fun i => (ee.symm i).1
  have hPX : Function.Injective PX := fun i j hij => ee.symm.injective (Subtype.ext hij)
  have hPXmem : ∀ P ∈ Sset, ∃ i, PX i = P := fun P hP => ⟨ee ⟨P, hP⟩, by simp [PX]⟩
  let δ : Fin Sset.card → ℝ := fun i => Θ.coeff (PX i)
  have hΘrange : ∀ P, P ∉ Set.range PX → Θ.coeff P = 0 := by
    intro P hP
    by_contra hne
    obtain ⟨i, hi⟩ := hPXmem P (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne))
    exact hP ⟨i, hi⟩
  have hKrange : ∀ P, P ∉ Set.range PX → K.coeff P = 0 := by
    intro P hP
    by_contra hne
    obtain ⟨i, hi⟩ := hPXmem P (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne))
    exact hP ⟨i, hi⟩
  have hΘsum : (∑ i, Finsupp.single (PX i) (δ i) : RDivisor S) = Θ :=
    sum_single_coeff_of_injective hPX hΘrange
  let D : (Fin Sset.card → ℝ) → RDivisor S := fun t =>
    Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (t i)
  let a : Fin Sset.card → (Fin Sset.card → ℚ) × ℚ := fun j =>
    (fun i => if i = j then 1 else 0, (K.coeff (PX j) : ℚ))
  have hDcoeff : ∀ t j, (D t).coeff (PX j) = ratAffineForm (a j) t := by
    intro t j
    simp only [D, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor]
    rw [(coeff_sum_single_of_injective hPX t).1 j]
    have hs : ∑ x, (((if x = j then 1 else 0 : ℚ)) : ℝ) * t x = t j := by
      simp [apply_ite, ite_mul, Finset.sum_ite_eq']
    simp only [ratAffineForm, a]
    rw [hs]
    push_cast
    ring
  have hDsupp : ∀ t, ↑(D t).support ⊆ Set.range PX := by
    intro t P hP
    have hP' : (D t).coeff P ≠ 0 := Finsupp.mem_support_iff.mp hP
    by_contra hPr
    apply hP'
    simp only [D, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor]
    rw [(coeff_sum_single_of_injective hPX t).2 P hPr, hKrange P hPr]
    simp
  have hDδ : D δ = Divisor.toRDivisor K + Θ := by
    change Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (δ i) = _
    rw [hΘsum]
  let KY : Divisor Y := Mori.RationalMap.transformDivisor μ K
  let Γ : (Fin Sset.card → ℝ) → RDivisor Y := fun t =>
    Mori.RationalMap.transformDivisor μ (∑ i, Finsupp.single (PX i) (t i))
  let SY : Finset (Mori.PrimeDivisor Y) :=
    Finset.univ.biUnion fun i => (Mori.RationalMap.transformPrimeDivisor μ (PX i)).toFinset
  let eY := SY.equivFin
  let PY : Fin SY.card → Mori.PrimeDivisor Y := fun j => (eY.symm j).1
  let bY : Fin SY.card → (Fin Sset.card → ℚ) × ℚ := fun j =>
    (fun i => if Mori.RationalMap.transformPrimeDivisor μ (PX i) = some (PY j) then 1 else 0, 0)
  have hΓcoeffP : ∀ t (F : Mori.PrimeDivisor Y), (Γ t).coeff F =
      ∑ i, if Mori.RationalMap.transformPrimeDivisor μ (PX i) = some F then t i else 0 := by
    intro t F
    simp only [Γ, map_sum, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Mori.RationalMap.transformDivisor_single]
    rcases hi : Mori.RationalMap.transformPrimeDivisor μ (PX i) with _ | Q'
    · simp
    · by_cases hQ' : Q' = F
      · subst hQ'
        simp
      · simp [Finsupp.single_apply, hQ']
  have hΓcoeff : ∀ t j, (Γ t).coeff (PY j) = ratAffineForm (bY j) t := by
    intro t j
    rw [hΓcoeffP]
    simp only [bY, ratAffineForm, Rat.cast_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hΓsupp : ∀ t, ↑(Γ t).support ⊆ Set.range PY := by
    intro t F hF
    have hF' : (Γ t).coeff F ≠ 0 := Finsupp.mem_support_iff.mp hF
    rw [hΓcoeffP] at hF'
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF'
    have hiF : Mori.RationalMap.transformPrimeDivisor μ (PX i) = some F := by
      by_contra hne
      exact hi (ite_eq_right hne)
    have hFS : F ∈ SY := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hiF]⟩
    exact ⟨eY ⟨F, hFS⟩, by simp [PY]⟩
  have hD' : ∀ t, Mori.RationalMap.transformDivisor μ (D t) =
      Divisor.toRDivisor KY + Γ t := fun t => by
    simp only [D, Γ, map_add, transformDivisor_toRDivisor, KY]
  have hPex : ∀ t, ∃ G, IsRCartierPullback p (D t) G := fun t =>
    (existsUnique_isRCartierPullback p (hSQ.isCartierCombination (D t))).exists
  choose P hP using hPex
  have hQex : ∀ t, ∃ G, IsRCartierPullback q (Divisor.toRDivisor KY + Γ t) G := fun t =>
    (existsUnique_isRCartierPullback q (hYQ.isCartierCombination _)).exists
  choose Q hQ using hQex
  have hqE : ∀ t,
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (P t - Q t) = 0 :=
    fun t => transformDivisor_sub_eq_zero_of_isInverse hres.isBirationalMorphism_fst
      hres.isBirationalMorphism_snd hinv hcompq hbc.not_isInverseExceptional (hD' t) (hP t)
      (hQ t)
  have hΓδ : Γ δ = Mori.RationalMap.transformDivisor μ Θ := by
    change Mori.RationalMap.transformDivisor μ (∑ i, Finsupp.single (PX i) (δ i)) = _
    rw [hΘsum]
  have hKΓδ : Divisor.toRDivisor KY + Γ δ =
      Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ) := by
    rw [hΓδ, map_add, transformDivisor_toRDivisor]
  have hPδ : P δ = pD := MMP.Flips.IsRCartierPullback.eq p (hP δ) (by rw [hDδ]; exact h1)
  have hQδ : Q δ = qD := MMP.Flips.IsRCartierPullback.eq q (hQ δ) (by rw [hKΓδ]; exact h2)
  have hEδ : 0 ≤ P δ - Q δ := by rw [hPδ, hQδ]; exact h3
  have hΓ0 : 0 ≤ Γ δ := by
    rw [hΓδ]; exact transformDivisor_nonneg μ hΘ0
  choose M hMc hMfree hMeq using fun i => (hM i).2
  have hm0 : ∀ i, 0 < m i := fun i => (hM i).1
  have hMR : ∀ i, Divisor.toRDivisor (M i) =
      (m i : ℝ) • (Divisor.toRDivisor KY + QDivisor.toRDivisor (Γm i)) := by
    intro i
    ext P
    have h1 := congrArg (fun q : QDivisor Y => q.coeff P) (hMeq i)
    simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toQDivisor, smul_eq_mul, zsmul_eq_mul] at h1
    simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul]
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
    push_cast at h2 ⊢
    exact h2
  have hconeSet : ∀ x ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γm i)),
      ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧
        Divisor.toRDivisor KY + x = ∑ i, c i • Divisor.toRDivisor (M i) := by
    intro x hx
    have hsub : convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γm i)) ⊆
        {x : RDivisor Y | ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧
          Divisor.toRDivisor KY + x = ∑ i, c i • Divisor.toRDivisor (M i)} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm0 i).ne'
        refine ⟨Pi.single i (1 / (m i : ℝ)), fun j => ?_, ?_⟩
        · by_cases h : j = i
          · subst h
            simp only [Pi.single_eq_same]
            positivity
          · simp [Pi.single_apply, h]
        · rw [Finset.sum_eq_single i]
          · rw [Pi.single_eq_same, hMR, smul_smul, one_div, inv_mul_cancel₀ hmi, one_smul]
          · intro j _ hj
            simp [Pi.single_apply, hj]
          · simp
      · intro x hx y hy α β hα hβ hαβ
        obtain ⟨c, hc, hx⟩ := hx
        obtain ⟨c', hc', hy⟩ := hy
        refine ⟨α • c + β • c', fun i => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg hα (hc i)) (mul_nonneg hβ (hc' i))
        · have h5 : Divisor.toRDivisor KY + (α • x + β • y) =
              α • (Divisor.toRDivisor KY + x) + β • (Divisor.toRDivisor KY + y) := by
            rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul]
          rw [h5, hx, hy, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul]
    exact hsub hx
  have hΓfam : IsRatAffineFamily Γ := isRatAffineFamily_of_coeff Γ PY bY hΓcoeff hΓsupp
  obtain ⟨-, hΓev⟩ := hΓfam.eventually_nonneg (V := Set.univ) ⟨∅, by simp⟩ (Set.mem_univ δ) hΓ0
  have hclose : ∀ᶠ t in 𝓝[(rationalAffineHull δ : Set (Fin Sset.card → ℝ))] δ,
      ∀ Q, |(Γ t).coeff Q - (Γ δ).coeff Q| < ε₀ := by
    obtain ⟨S₀, β, hS₀, hβ⟩ := id hΓfam
    have hnear : ∀ᶠ t in 𝓝 δ, ∀ Q ∈ S₀, |(Γ t).coeff Q - (Γ δ).coeff Q| < ε₀ := by
      rw [Filter.eventually_all_finset]
      intro Q _
      have hc : Continuous fun t => ratAffineForm (β Q) t := continuous_ratAffineForm _
      have h2 := hc.continuousAt (x := δ) |>.eventually
        (Metric.ball_mem_nhds (ratAffineForm (β Q) δ) hε₀)
      filter_upwards [h2] with t ht
      rw [hβ, hβ]
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    filter_upwards [nhdsWithin_le_nhds hnear] with t ht Q
    by_cases hQ : Q ∈ S₀
    · exact ht Q hQ
    · rw [hβ t Q, hβ δ Q, hS₀ Q hQ]
      simpa [ratAffineForm] using hε₀
  have hcone : ∀ᶠ t in 𝓝[(rationalAffineHull δ : Set (Fin Sset.card → ℝ))] δ,
      ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧
        Divisor.toRDivisor KY + Γ t = ∑ i, c i • Divisor.toRDivisor (M i) := by
    filter_upwards [hΓev, hclose, self_mem_nhdsWithin] with t ⟨_, hsupp⟩ hcl ht
    have hmem : IsInSmallestRationalAffineHull (Γ δ) (Γ t) :=
      ⟨hsupp.le, fun c q hc => hΓfam.relation ht c q hc⟩
    rw [hΓδ] at hmem
    refine hconeSet _ (hhull (Γ t) hmem fun Q => ?_)
    have := hcl Q
    rwa [hΓδ] at this
  obtain ⟨r, hr, hev⟩ := fixedParts_of_cone (sT := p ≫ sS) hSQ hYQ hWp hT.1 f fY hfs hfYs μ p q
    hres.isBirationalMorphism_fst hres.isBirationalMorphism_snd rfl hres.comp_eq_comp hZc D PX a
    hDcoeff hDsupp KY Γ PY bY hΓcoeff hΓsupp hD' P Q hP hQ hqE hEδ M hMc
    (fun i => ⟨1, one_pos, by simpa using hMfree i⟩) hcone
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hev⟩ := hev
  refine ⟨ε, hε, r, hr, fun Φ hΦ _ hclose k hk Dc hDc hDk => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ, hne⟩ := exists_ne_zero_mem_divisorialSubmodule_top hfb ((r : ℤ) • Dc)
    exact (Submodule.ne_bot_iff _).2 ⟨φ, hφ, hne⟩
  · have hmem := mem_rationalAffineHull_of_isInSmallestRationalAffineHull PX hΦ
    have hdist : dist (fun i => Φ (PX i)) δ < ε :=
      (dist_pi_lt_iff hε).mpr fun i => by rw [Real.dist_eq]; exact hclose (PX i)
    have hΦsupp : ∀ P, P ∉ Set.range PX → Φ.coeff P = 0 := by
      intro P hP
      by_contra hne
      obtain ⟨i, hi⟩ := hPXmem P (Finset.mem_union_right _ (hΦ.1 (Finsupp.mem_support_iff.2 hne)))
      exact hP ⟨i, hi⟩
    have hcoord : D (fun i => Φ (PX i)) = Divisor.toRDivisor K + Φ := by
      change Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (Φ.coeff (PX i)) = _
      rw [sum_single_coeff_of_injective hPX hΦsupp]
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hrk : Divisor.toRDivisor ((r : ℤ) • Dc) = (k : ℝ) • D (fun i => Φ (PX i)) := by
      rw [hcoord, map_zsmul, ← hDk, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul]
      congr 1
      field_simp
    intro G hG
    have := hev hdist hmem k hk Dc hDc hrk G hG
    rwa [hDδ] at this

end MMP.BCHM.ExistenceOfLogTerminalModels
