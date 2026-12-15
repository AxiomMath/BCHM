module
public import MMP.AlgebraicGeometry.Singularities.Snc.ChartUnlabelledComponents
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Divisor.AlgebraicHartogsUnits
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.IdealSheafComap
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Local equations of the Kawamata data in an snc chart

Let `B` be a smooth variety over a field `k`, `G` a reduced snc divisor on `B` and
`(q : V ⟶ B, b'', z, λ)` an snc chart of `(B, G)` at `b` with `r` coordinates. Let `M` be a
divisor on `B` and, for `t` in an index set `T`, let `m_t ≥ 0` be an integer, `E_t` a sum of
pairwise distinct components of `G`, and `f_t ∈ K(B)^×` a rational function with
`div(f_t) = E_t - m_t M`.

Then the pull-backs of the `f_t` have a simultaneous monomial form near `b''`: there are an
affine open neighbourhood `V' ⊆ V` of `b''`, a nonzero `γ ∈ K(V)` and units `ε_t ∈ 𝒪(V')^×` with
`q^* f_t = ε_t γ^{-m_t} ∏_{λ(l) ⊆ Supp E_t} z_l` in `K(V)` for every `t`.

Indeed `q^* λ(l) = div(z_l)` and `q^* P = 0` for the components `P` of `G` that are not labels,
so `div(q^* f_t) = ∑_{λ(l) ⊆ Supp E_t} div(z_l) - m_t q^* M`; on the smooth `V` the divisor
`q^* M` is `div(γ)` near `b''`, and the quotient `ε_t` has trivial divisor there, hence is a unit
on an affine neighbourhood by algebraic Hartogs.

## Main results

* `IsSNCChart.exists_functionFieldMap_eq_mul_zpow_mul_prod`: the local equations of the `f_t` in
  the chart.

## Implementation notes

* The source works over `ℂ`; the statement is over an arbitrary field `k`.
* The rational functions `f_t` are units of `Mori.RationalFunctions B`, as required by
  `Mori.principalDivisor`, and are sent to the function field by
  `Mori.rationalFunctionsEquivFunctionField`. The pull-back `K(B) → K(V)` is
  `AlgebraicGeometry.functionFieldMap q`. It needs `V` integral and `q` dominant; both follow from
  `IsSNCChart` (`V` is a variety, and an étale morphism of varieties is dominant by
  `isDominant_and_topologicalKrullDim_eq_of_etale`) and are recorded as instances.
* The instances on `B` (integral, locally Noetherian, quasi-compact, normal) follow from
  `IsSNCPair` and are those under which principal divisors are defined.
* "`E_t` is a sum of pairwise distinct components of `G`" says that `E_t = ∑_{P ∈ S} P` for a
  finite set `S` of components of `G`. For such `E_t`, a prime divisor `λ(l)` is contained in
  `Supp E_t` exactly when it is a component of `E_t`, so the condition `λ(l) ⊆ Supp E_t` is written
  `λ(l) ∈ E_t.support`.
* Regular functions on `V` and on `V'` are sent to `K(V)` by
  `AlgebraicGeometry.Scheme.germToFunctionField`; `V'` and `V` are nonempty since they contain
  `b''`.
* The source takes `T` finite and `b` closed; neither is used, since `V'` and `γ` depend only on
  `M`, and the statement is made for any index type `T` and any point `b`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-! ### Auxiliary results -/

section Auxiliary

/-- Orders of rational functions are preserved by an étale morphism at a point of codimension
one: `v_y(f^* g) = v_{f y}(g)`. -/
private theorem ord_functionFieldMap_of_etale' {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [Etale f] [IsDominant f] {y : Y} (hy : Order.coheight y = 1)
    (hfy : Order.coheight (f y) = 1) (g : X.functionField) :
    Y.ord (functionFieldMap f g) y = X.ord g (f y) := by
  by_cases hg : g = 0
  · simp [hg]
  have := Helpers_lem_tsr_etale_divisor_lift.isDiscreteValuationRing_stalk_of_coheight hy
  have := Helpers_lem_tsr_etale_divisor_lift.isDiscreteValuationRing_stalk_of_coheight hfy
  have h := Helpers_lem_tsr_etale_divisor_lift.ordFrac_map_eq (K := X.functionField)
    (K' := Y.functionField) (f.stalkMap y).hom
    (MMP.Etale.stalkMap_structure f y).2.2.1 (functionFieldMap f)
    (MMP.Mori.functionFieldMap_algebraMap_stalk f y) g
  rw [Scheme.ord_eq_iff hy ((map_ne_zero _).mpr hg), Scheme.ordHom]
  have h2 := (Scheme.ord_eq_iff hfy hg (n := X.ord g (f y))).mp rfl
  rw [Scheme.ordHom] at h2
  exact h.trans h2

/-- The extension of function fields along a dominant morphism sends the germ of a section over
`U` to the germ of its pull-back over `g⁻¹ U`. -/
private theorem functionFieldMap_germToFunctionField' {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (g : Y ⟶ X) [IsDominant g] (U : X.Opens) [Nonempty U]
    [Nonempty (g ⁻¹ᵁ U)] (a : Γ(X, U)) :
    functionFieldMap g (X.germToFunctionField U a) =
      Y.germToFunctionField (g ⁻¹ᵁ U) (g.app U a) := by
  have hY : genericPoint Y ∈ g ⁻¹ᵁ U :=
    Helpers_lem_tsr_etale_divisor_lift.genericPoint_mem_of_nonempty (by
      obtain ⟨y⟩ := ‹Nonempty (g ⁻¹ᵁ U)›
      exact ⟨y.1, y.2⟩)
  have hx : g (genericPoint Y) ∈ U := hY
  have h1 := MMP.Mori.functionFieldMap_algebraMap_stalk g (genericPoint Y)
    (X.presheaf.germ U (g (genericPoint Y)) hx a)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := U) hx a] at h1
  erw [Scheme.Hom.germ_stalkMap_apply g U (genericPoint Y) hx a] at h1
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := g ⁻¹ᵁ U) hY _] at h1
  exact h1

/-- A unit of `K(B)` which restricts to the germ of a section `g` over `U` at the generic points
of the components is the image of `g` in the function field. -/
private theorem equiv_eq_germToFunctionField' {B : Scheme.{u}} [IsIntegral B] {U : B.Opens}
    [Nonempty U] (g : Γ(B, U)) (φ : (RationalFunctions B)ˣ)
    (hgerm : ∀ (Z : irreducibleComponents B) (hZ : componentGenericPoint B Z ∈ U),
      (φ : RationalFunctions B) Z = B.presheaf.germ U _ hZ g) :
    rationalFunctionsEquivFunctionField B (φ : RationalFunctions B) =
      B.germToFunctionField U g := by
  have hξ : genericPoint B ∈ U :=
    Helpers_lem_tsr_etale_divisor_lift.genericPoint_mem_of_nonempty (by
      obtain ⟨y⟩ := ‹Nonempty U›
      exact ⟨y.1, y.2⟩)
  apply (rationalFunctionsEquivFunctionField B).symm.injective
  rw [RingEquiv.symm_apply_apply]
  funext Z
  have hZ : componentGenericPoint B Z ∈ U := by
    rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq]; exact hξ
  rw [hgerm Z hZ]
  exact (Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    U g hξ Z hZ).symm

/-- A prime divisor whose generic point lies on another prime divisor is that prime divisor. -/
private theorem eq_of_genericPoint_mem_support'' {Y : Scheme.{u}} {E P : Mori.PrimeDivisor Y}
    (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [Mori.PrimeDivisor.coheight_genericPoint, Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- The stalk of the ideal sheaf of the principal closed subscheme `V(z₀)` of an affine scheme. -/
private theorem stalk_ofIdealTop_span' {V : Scheme.{u}} [IsAffine V] (z0 : Γ(V, ⊤)) (x : V) :
    IdealSheafData.stalk (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})) x =
      Ideal.span {V.presheaf.germ ⊤ x trivial z0} := by
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ x ⟨⊤, isAffineOpen_top V⟩ trivial,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  simp [Ideal.map_span]

open scoped Classical in
/-- The order along a prime divisor `Γ'` of `V` of the equation `z₀` of the preimage of a prime
divisor `P` of `B` under an étale morphism: it is `1` if `Γ'` lies over `P` and `0` otherwise. -/
private theorem ord_germToFunctionField_top_eq {B V : Scheme.{u}} [IsIntegral B]
    [IsLocallyNoetherian B] [IsNormal B] [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsAffine V] (q : V ⟶ B) [Etale q] [IsDominant q]
    (hloc : ∀ (P : Mori.PrimeDivisor B) (x : B), ∃ U : B.affineOpens, x ∈ (U : B.Opens) ∧
      ∃ (g : Γ(B, U)) (φ : (RationalFunctions B)ˣ),
        (∀ (Z : irreducibleComponents B) (hZ : componentGenericPoint B Z ∈ (U : B.Opens)),
          (φ : RationalFunctions B) Z = B.presheaf.germ U _ hZ g) ∧
        Divisor.IsLocalEquation (Finsupp.single P 1) U φ ∧ P.idealSheaf.ideal U = Ideal.span {g})
    (P : Mori.PrimeDivisor B) (z0 : Γ(V, ⊤))
    (hq : P.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0}))
    (Γ' : Mori.PrimeDivisor V) (F : Mori.PrimeDivisor B) (hF : F.genericPoint = q Γ'.genericPoint)
    [Nonempty (⊤ : V.Opens)] :
    V.ord (V.germToFunctionField ⊤ z0) Γ'.genericPoint = if F = P then 1 else 0 := by
  classical
  have hcohη : Order.coheight Γ'.genericPoint = 1 := Γ'.coheight_genericPoint
  have hcohq : Order.coheight (q Γ'.genericPoint) = 1 := hF ▸ F.coheight_genericPoint
  have halg : algebraMap (V.presheaf.stalk Γ'.genericPoint) V.functionField
      ((V.presheaf.germ ⊤ Γ'.genericPoint trivial).hom z0) = V.germToFunctionField ⊤ z0 :=
    Scheme.algebraMap_germ_eq_germToFunctionField V (U := ⊤) trivial z0
  have hstalk : IdealSheafData.stalk (P.idealSheaf.comap q) Γ'.genericPoint =
      Ideal.span {(V.presheaf.germ ⊤ Γ'.genericPoint trivial).hom z0} := by
    rw [hq]; exact stalk_ofIdealTop_span' z0 _
  by_cases hFP : F = P
  · subst hFP
    rw [if_pos rfl]
    obtain ⟨U, hUx, g, φ, hgerm, hlocEq, hideal⟩ := hloc F (q Γ'.genericPoint)
    have hQU : Γ'.genericPoint ∈ q ⁻¹ᵁ (U : B.Opens) := hUx
    have hcomap := MMP.stalk_comap_eq_span F.idealSheaf q U hideal hQU
    haveI : Nonempty (U : B.Opens) := ⟨⟨q Γ'.genericPoint, hUx⟩⟩
    haveI : Nonempty (q ⁻¹ᵁ (U : B.Opens)) := ⟨⟨Γ'.genericPoint, hQU⟩⟩
    have hFsupp : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hcoeff : F.ord φ = 1 := by
      have := hlocEq F ⟨F.genericPoint, hFsupp, hF ▸ hUx⟩
      simpa [DivisorWithCoeffs.coeff_apply] using this.symm
    have h1 : V.ord (V.germToFunctionField (q ⁻¹ᵁ (U : B.Opens)) (q.app U g))
        Γ'.genericPoint = 1 := by
      rw [← functionFieldMap_germToFunctionField', ord_functionFieldMap_of_etale' q hcohη hcohq,
        ← hF, ← equiv_eq_germToFunctionField' g φ hgerm,
        ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      exact hcoeff
    have hassoc : Associated ((V.presheaf.germ ⊤ Γ'.genericPoint trivial).hom z0)
        ((V.presheaf.germ (q ⁻¹ᵁ (U : B.Opens)) Γ'.genericPoint hQU).hom (q.app U g)) :=
      Ideal.span_singleton_eq_span_singleton.mp (hstalk.symm.trans hcomap)
    obtain ⟨u, hu⟩ := hassoc
    have hu' : V.germToFunctionField ⊤ z0 *
        algebraMap (V.presheaf.stalk Γ'.genericPoint) V.functionField (u : _) =
        V.germToFunctionField (q ⁻¹ᵁ (U : B.Opens)) (q.app U g) := by
      rw [← halg, ← map_mul, hu]
      exact Scheme.algebraMap_germ_eq_germToFunctionField V (U := q ⁻¹ᵁ (U : B.Opens)) hQU _
    have hne : V.germToFunctionField (q ⁻¹ᵁ (U : B.Opens)) (q.app U g) ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    have hz0 : V.germToFunctionField ⊤ z0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hu'
      exact hne hu'.symm
    have hunit : V.ord (algebraMap (V.presheaf.stalk Γ'.genericPoint) V.functionField (u : _))
        Γ'.genericPoint = 0 :=
      Γ'.ord_algebraMap_of_isUnit (a := (u : V.presheaf.stalk Γ'.genericPoint)) u.isUnit
    have hunit0 : algebraMap (V.presheaf.stalk Γ'.genericPoint) V.functionField (u : _) ≠ 0 :=
      (u.isUnit.map _).ne_zero
    have := Scheme.ord_mul (x := Γ'.genericPoint) hz0 hunit0
    rw [hu', hunit, add_zero] at this
    rw [← this, h1]
  · rw [if_neg hFP]
    have hnot : q Γ'.genericPoint ∉ P.support := fun h =>
      hFP (eq_of_genericPoint_mem_support'' (hF ▸ h))
    have htop : IdealSheafData.stalk (P.idealSheaf.comap q) Γ'.genericPoint = ⊤ := by
      refine (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr ?_
      rw [Scheme.IdealSheafData.support_comap]
      exact hnot
    rw [hstalk, Ideal.span_singleton_eq_top] at htop
    rw [← halg]
    exact Γ'.ord_algebraMap_of_isUnit (a := (V.presheaf.germ ⊤ Γ'.genericPoint trivial).hom z0) htop

/-- The generic point of an integral scheme does not lie on a prime divisor. -/
private theorem genericPoint_notMem_support' {B : Scheme.{u}} [IsIntegral B]
    (P : Mori.PrimeDivisor B) : genericPoint B ∉ P.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h1 : P.genericPoint ⤳ genericPoint B := specializes_iff_mem_closure.mpr h
  have h2 : genericPoint B ⤳ P.genericPoint := (genericPoint_spec B).specializes trivial
  have heq : P.genericPoint = genericPoint B := (h1.antisymm h2).eq
  have hc := P.coheight_genericPoint
  rw [heq] at hc
  have h0 : Order.coheight (genericPoint B) = 0 := by
    refine Order.coheight_eq_zero.mpr fun b hb => ?_
    exact (genericPoint_spec B).specializes trivial
  rw [h0] at hc
  exact absurd hc (by decide)

/-- The equation `z₀` of the preimage of a prime divisor `P` under a dominant morphism from an
affine integral scheme is nonzero in the function field. -/
private theorem germToFunctionField_top_ne_zero {B V : Scheme.{u}} [IsIntegral B] [IsIntegral V]
    [IsAffine V] (q : V ⟶ B) [IsDominant q] (P : Mori.PrimeDivisor B) (z0 : Γ(V, ⊤))
    (hq : P.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0}))
    [Nonempty (⊤ : V.Opens)] : V.germToFunctionField ⊤ z0 ≠ 0 := by
  have hgen : q (genericPoint V) = genericPoint B := map_genericPoint_of_isDominant q
  have hnot : genericPoint B ∉ P.support := genericPoint_notMem_support' P
  have htop : IdealSheafData.stalk (P.idealSheaf.comap q) (genericPoint V) = ⊤ := by
    refine (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr ?_
    rw [Scheme.IdealSheafData.support_comap]
    show q (genericPoint V) ∉ P.support
    rw [hgen]; exact hnot
  rw [hq, stalk_ofIdealTop_span', Ideal.span_singleton_eq_top] at htop
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField V (U := ⊤) trivial z0]
  exact (htop.map _).ne_zero

/-- The order of a finite product of nonzero rational functions is the sum of the orders. -/
private theorem ord_finset_prod' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {ι : Type*} (s : Finset ι) (g : ι → X.functionField) (hg : ∀ i ∈ s, g i ≠ 0) (x : X) :
    X.ord (∏ i ∈ s, g i) x = ∑ i ∈ s, X.ord (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have := Scheme.ord_mul (X := X) (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
    rw [mul_one] at this
    omega
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      Scheme.ord_mul (hg j (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

open scoped Classical in
/-- The coefficients of a sum of distinct prime divisors are `0` and `1`. -/
private theorem apply_sum_single' {ι : Type*} (S : Finset ι) (P : ι) :
    (∑ Q ∈ S, Finsupp.single Q (1 : ℤ)) P = if P ∈ S then 1 else 0 := by
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

open scoped Classical in
/-- The support of a sum of distinct prime divisors is the set of the summands. -/
private theorem support_sum_single' {ι : Type*} (S : Finset ι) :
    (∑ Q ∈ S, Finsupp.single Q (1 : ℤ)).support = S := by
  ext P
  rw [Finsupp.mem_support_iff, apply_sum_single']
  split_ifs with h <;> simp [h]

open scoped Classical in
/-- Counting the labels equal to `F` among those lying in `S`. -/
private theorem sum_ite_label_eq' {n : ℕ} {ι : Type*} (lab : Fin n → ι)
    (hinj : Function.Injective lab) (S : Finset ι) (F : ι) (hF : F ∈ S → ∃ l, lab l = F) :
    ∑ l ∈ Finset.univ.filter (fun l => lab l ∈ S), (if F = lab l then (1 : ℤ) else 0) =
      if F ∈ S then 1 else 0 := by
  by_cases hFS : F ∈ S
  · obtain ⟨l₀, hl₀⟩ := hF hFS
    rw [if_pos hFS, Finset.sum_eq_single l₀]
    · rw [if_pos hl₀.symm]
    · intro l _ hl
      rw [if_neg]
      intro h
      exact hl (hinj (h.symm.trans hl₀.symm))
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀ ▸ hFS⟩) h
  · rw [if_neg hFS]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [if_neg]
    intro h
    exact hFS (h ▸ (Finset.mem_filter.mp hl).2)

end Auxiliary

open scoped Classical in
/-- **Local equations of the Kawamata data in an snc chart.** Let `(q, b'', z, λ)` be an snc chart
of the snc pair `(B, G)` at `b`, `M` a divisor on `B`, and for `t ∈ T` let `m_t ≥ 0`, `E_t` a sum
of pairwise distinct components of `G` and `f_t` a rational function with
`div(f_t) = E_t - m_t M`. Then there are an affine open neighbourhood `V'` of `b''`, a nonzero
`γ ∈ K(V)` and units `ε_t ∈ 𝒪(V')^×` with `q^* f_t = ε_t γ^{-m_t} ∏_{λ(l) ∈ E_t} z_l` in
`K(V)`. -/
@[mmp "lem_tsr_ak_kummer_local_equations"]
public theorem IsSNCChart.exists_functionFieldMap_eq_mul_zpow_mul_prod
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [IsIntegral B]
    [IsLocallyNoetherian B] [CompactSpace B] [IsNormal B] {G : Divisor B}
    (hBG : IsSNCPair sB G) {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b'' : V} {r : ℕ}
    {z : Fin r → Γ(V, ⊤)} {lab : Fin r → {E : Mori.PrimeDivisor B // E ∈ G.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB G b q b'' z lab) [IsIntegral V] [IsDominant q]
    (M : Divisor B) {T : Type*} (m : T → ℕ) (E : T → Divisor B)
    (hE : ∀ t, ∃ S : Finset (Mori.PrimeDivisor B), S ⊆ G.support ∧
      E t = ∑ P ∈ S, Finsupp.single P 1)
    (f : T → (RationalFunctions B)ˣ)
    (hf : ∀ t, principalDivisor (f t) = E t - m t • M) :
    ∃ (V' : V.Opens) (hV' : b'' ∈ V') (γ : V.functionField) (ε : T → Γ(V, V')ˣ),
      IsAffineOpen V' ∧ γ ≠ 0 ∧ ∀ t,
        haveI : Nonempty V' := ⟨⟨b'', hV'⟩⟩
        haveI : Nonempty (⊤ : V.Opens) := ⟨⟨b'', trivial⟩⟩
        functionFieldMap q (rationalFunctionsEquivFunctionField B (f t)) =
          V.germToFunctionField V' (ε t : Γ(V, V')) * γ ^ (-(m t : ℤ)) *
            ∏ l ∈ Finset.univ.filter (fun l => (lab l).1 ∈ (E t).support),
              V.germToFunctionField ⊤ (z l) := by
  classical
  haveI := hc.isAffine
  haveI := hc.etale
  haveI hvar := hc.isVariety
  haveI hvarB := hBG.isVariety
  haveI : LocallyOfFinitePresentation sB :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sB)).mpr inferInstance
  haveI hsm : Smooth sB := (isSmoothScheme_iff sB).mp hBG.isSmoothScheme
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f := q ≫ sB)
  haveI : IsNormal V := isNormal_of_smooth_over_field (q ≫ sB)
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hBG.isVariety, hsm⟩
  obtain ⟨hcart, hloc, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB
  obtain ⟨U, hbU, μ, hμ⟩ := hcart M b
  have hb'' : b'' ∈ q ⁻¹ᵁ U := by
    show q.base b'' ∈ U
    rw [hc.base_apply]; exact hbU
  obtain ⟨W, hb''W, hWU⟩ := MMP.exists_affineOpens_le hb''
  haveI hVne : Nonempty (W.1 : V.Opens) := ⟨⟨b'', hb''W⟩⟩
  haveI hVtop : Nonempty (⊤ : V.Opens) := ⟨⟨b'', trivial⟩⟩
  have hμ0 : rationalFunctionsEquivFunctionField B (μ : RationalFunctions B) ≠ 0 :=
    (μ.isUnit.map _).ne_zero
  obtain ⟨γ, hγ⟩ : ∃ γ : V.functionField, γ = functionFieldMap q
      (rationalFunctionsEquivFunctionField B (μ : RationalFunctions B)) := ⟨_, rfl⟩
  have hγ0 : γ ≠ 0 := by
    rw [hγ]; exact (map_ne_zero (functionFieldMap q)).mpr hμ0
  have hz0 : ∀ l, V.germToFunctionField ⊤ (z l) ≠ 0 := fun l =>
    germToFunctionField_top_ne_zero q (lab l).1 (z l) (hc.comap_idealSheaf l)
  have hat0 : ∀ t, functionFieldMap q (rationalFunctionsEquivFunctionField B (f t)) ≠ 0 :=
    fun t => (map_ne_zero (functionFieldMap q)).mpr ((f t).isUnit.map _).ne_zero
  obtain ⟨Pr, hPr⟩ : ∃ Pr : T → V.functionField, ∀ t, Pr t =
      ∏ l ∈ Finset.univ.filter (fun l => (lab l).1 ∈ (E t).support),
        V.germToFunctionField ⊤ (z l) := ⟨_, fun _ => rfl⟩
  have hPr0 : ∀ t, Pr t ≠ 0 := fun t => by
    rw [hPr]; exact Finset.prod_ne_zero_iff.mpr fun l _ => hz0 l
  obtain ⟨δ, hδ⟩ : ∃ δ : T → V.functionField, ∀ t, δ t =
      functionFieldMap q (rationalFunctionsEquivFunctionField B (f t)) * γ ^ (m t : ℤ) *
        (Pr t) ^ (-1 : ℤ) := ⟨_, fun _ => rfl⟩
  have hδ0 : ∀ t, δ t ≠ 0 := fun t => by
    rw [hδ]
    exact mul_ne_zero (mul_ne_zero (hat0 t) (zpow_ne_zero _ hγ0)) (zpow_ne_zero _ (hPr0 t))
  have hord : ∀ (t : T) (Γ' : Mori.PrimeDivisor V),
      (PrimeDivisor.support Γ' ∩ (W.1 : Set V)).Nonempty →
      V.ord (δ t) Γ'.genericPoint = 0 := by
    intro t Γ' hΓ'
    have hηW : Γ'.genericPoint ∈ W.1 := (Γ'.genericPoint_mem_iff W.1).mpr hΓ'
    have hηU : q Γ'.genericPoint ∈ U := hWU hηW
    obtain ⟨F, hF⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq q Γ'
    have hcohη : Order.coheight Γ'.genericPoint = 1 := Γ'.coheight_genericPoint
    have hcohq : Order.coheight (q Γ'.genericPoint) = 1 := hF ▸ F.coheight_genericPoint
    have hFsupp : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    obtain ⟨S, hSG, hES⟩ := hE t
    have hsupp : (E t).support = S := by rw [hES]; exact support_sum_single' S
    have hA : V.ord (functionFieldMap q (rationalFunctionsEquivFunctionField B (f t)))
        Γ'.genericPoint = (E t) F - (m t : ℤ) * M F := by
      rw [ord_functionFieldMap_of_etale' q hcohη hcohq, ← hF,
        ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      have h1 : F.ord (f t) = (principalDivisor (f t)) F := rfl
      rw [h1, hf t, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hG : V.ord γ Γ'.genericPoint = M F := by
      rw [hγ, ord_functionFieldMap_of_etale' q hcohη hcohq, ← hF,
        ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      have := hμ F ⟨F.genericPoint, hFsupp, hF ▸ hηU⟩
      simpa [DivisorWithCoeffs.coeff_apply] using this.symm
    have hsumord : V.ord (Pr t) Γ'.genericPoint =
        ∑ l ∈ Finset.univ.filter (fun l => (lab l).1 ∈ (E t).support),
          (if F = (lab l).1 then (1 : ℤ) else 0) := by
      rw [hPr, ord_finset_prod' _ _ (fun l _ => hz0 l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact ord_germToFunctionField_top_eq q hloc (lab l).1 (z l) (hc.comap_idealSheaf l) Γ' F hF
    have hFex : F ∈ (E t).support → ∃ l, (lab l).1 = F := by
      intro hFS
      rw [hsupp] at hFS
      by_contra hno
      have h0 := hc.preimage_support_eq_empty (hSG hFS) fun l h => hno ⟨l, h⟩
      have hmem : Γ'.genericPoint ∈ q.base ⁻¹' F.support := by
        show q.base Γ'.genericPoint ∈ F.support
        rw [← hF]; exact hFsupp
      rw [h0] at hmem
      exact hmem
    have hcount := sum_ite_label_eq' (fun l => (lab l).1)
      (fun a b h => hc.injective (Subtype.ext h)) (E t).support F hFex
    have hEF : (E t) F = if F ∈ (E t).support then 1 else 0 := by
      rw [hsupp, hES]; exact apply_sum_single' S F
    rw [hδ, Scheme.ord_mul (mul_ne_zero (hat0 t) (zpow_ne_zero _ hγ0)) (zpow_ne_zero _ (hPr0 t)),
      Scheme.ord_mul (hat0 t) (zpow_ne_zero _ hγ0), MMP.Mori.ord_zpow _ hγ0,
      MMP.Mori.ord_zpow _ (hPr0 t), hA, hG, hsumord]
    rw [hcount, hEF]
    ring
  choose ε hε using fun t =>
    MMP.Threefold.Bridges.exists_units_germToFunctionField_eq_of_forall_ord_eq_zero W.1
      (hδ0 t) (hord t)
  refine ⟨W.1, hb''W, γ, ε, W.2, hγ0, fun t => ?_⟩
  dsimp only
  rw [hε t, hδ]
  have hg : γ ^ (m t : ℤ) ≠ 0 := zpow_ne_zero _ hγ0
  rw [zpow_neg_one, zpow_neg, ← hPr]
  have hP := hPr0 t
  field_simp

end MMP
