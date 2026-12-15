module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSum
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Resolution.TransformRestriction

/-!
# The transform of a homogenized sum

For a finite family `(ℐ_i, a_i)_{i ∈ ι}` of marked ideals on a scheme `W` and a natural number `c`,
the homogenized sum `Σ_c((ℐ_i, a_i)_i)` is the ideal `⨆_{l ∈ Λ} ∏_i ℐ_i^{l_i}` with marking `c`,
where `Λ = {l : ι → ℕ | ∑_i l_i a_i = c}`.

If `S` is a cobordant sequence `W_n → ⋯ → W_0 = W` which is `(ℐ_i, a_i)`-admissible for every `i`
and `Σ_c((ℐ_i, a_i)_i)`-admissible, then the transform `S^c` along `S` commutes with the
homogenized sum: `S^c(Σ_c((ℐ_i, a_i)_i)) = Σ_c((S^c(ℐ_i, a_i))_i)`.

At each cobordant blow-up, with exceptional coordinate `s`, the controlled transform
`cobordantControlledTransform` divides by `s^c`, and for `l ∈ Λ` one has `c = ∑_i l_i a_i`, so
`s^{-c} ∏_i ℐ_i^{l_i} = ∏_i (s^{-a_i} ℐ_i)^{l_i}`.

## Main results

* `MarkedIdeal.homogenizedSum_transform`: the transform of a homogenized sum along an admissible
  cobordant sequence is the homogenized sum of the transforms.

## Implementation notes

* No hypotheses such as `a_i ≥ 1`, `c ≥ 1` or `a_i ∣ c` are assumed: the identity
  `S^c(Σ_c((ℐ_i, a_i)_i)) = Σ_c((S^c(ℐ_i, a_i))_i)` holds for arbitrary markings `a_i` and `c`, the
  supremum over `Λ` being taken in the complete lattice of ideal sheaves.
* The admissibility of `Σ_c((ℐ_i, a_i)_i)` is a hypothesis of
  `MarkedIdeal.homogenizedSum_transform` but is not used; only the admissibility of each
  `(ℐ_i, a_i)` is. On each cobordant blow-up `σ` the exceptional coordinate `s` is a
  non-zero-divisor, hence generates an effective Cartier divisor, and admissibility gives
  `σ^* ℐ_i = s^{a_i} ℐ_i'`, where `ℐ_i'` is the controlled transform of `ℐ_i`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

section sheaf

variable {X : Scheme.{u}}

private theorem ofIdealTop_span_mul (x y : Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {x}) *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {y}) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {x * y}) := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, map_mul]

private theorem ofIdealTop_span_one :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {(1 : Γ(X, ⊤))}) = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.span_singleton_one, Ideal.map_top,
    Scheme.IdealSheafData.ideal_top]
  rfl

private theorem ofIdealTop_span_pow (x : Γ(X, ⊤)) (a : ℕ) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {x ^ a}) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {x}) ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero, ofIdealTop_span_one]
  | succ a ih => rw [pow_succ, pow_succ, ← ih, ofIdealTop_span_mul]

private theorem ideal_iSup_sheaf {ι : Sort*} (J : ι → X.IdealSheafData) :
    (⨆ i, J i).ideal = ⨆ i, (J i).ideal := by
  rw [← sSup_range, Scheme.IdealSheafData.ideal_sSup, ← Set.range_comp, sSup_range]
  rfl

private theorem mul_iSup_sheaf {ι : Sort*} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) :
    I * ⨆ i, J i = ⨆ i, I * J i := by
  apply Scheme.IdealSheafData.ext
  rw [Scheme.IdealSheafData.ideal_mul, ideal_iSup_sheaf, ideal_iSup_sheaf]
  funext U
  simp only [Pi.mul_apply, iSup_apply, Scheme.IdealSheafData.ideal_mul, Ideal.mul_iSup]

private theorem comap_iSup_sheaf {Y : Scheme.{u}} (g : Y ⟶ X) {ι : Sort*}
    (J : ι → X.IdealSheafData) : (⨆ i, J i).comap g = ⨆ i, (J i).comap g :=
  (Scheme.IdealSheafData.map_gc g).l_iSup

private theorem comap_prod_sheaf {Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type*} (t : Finset ι)
    (J : ι → X.IdealSheafData) : (∏ i ∈ t, J i).comap g = ∏ i ∈ t, (J i).comap g := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top]
    exact Scheme.IdealSheafData.one_eq_top.symm
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Stacks.IdealSheaf.comap_mul, ih]

private theorem comap_pow_sheaf {Y : Scheme.{u}} (g : Y ⟶ X) (J : X.IdealSheafData) (n : ℕ) :
    (J ^ n).comap g = J.comap g ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
    exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih => rw [pow_succ, pow_succ, Stacks.IdealSheaf.comap_mul, ih]

/-- Dividing a product by an effective Cartier divisor: `(D · J : D) = J`. -/
private theorem idealColon_mul_cancel_left' (D J : X.IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    Resolution.idealColon (D * J) D = J := by
  have h1 : Resolution.idealColon (D * J) D = (D * J).colon D
      (fg_ideal_of_isEffectiveCartierDivisor D hD) :=
    Scheme.IdealSheafData.ofIdeals_ideal ((D * J).colon D _)
  rw [h1]
  choose U hU hxU b hb hgen using
    fun x : X => Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
    (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
  rw [Scheme.IdealSheafData.ideal_colon, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hgen x]
  ext d
  rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨z, hz, hzd⟩ => ((hb x).left (show b x * d = b x * z by rw [hzd]; ring)) ▸ hz,
    fun hd => ⟨d, hd, mul_comm _ _⟩⟩

end sheaf

private theorem step_aux {W W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (hs : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})))
    {ι : Type v} [Fintype ι] (c : ℕ) (ℐ : ι → W.IdealSheafData) (a : ι → ℕ)
    (h : ∀ i, (ℐ i).comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a i})) :
    cobordantControlledTransform σ s (⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c), ∏ i, ℐ i ^ l i) c =
      ⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c),
        ∏ i, cobordantControlledTransform σ s (ℐ i) (a i) ^ l i := by
  set E := Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) with hEdef
  have hE : ∀ a : ℕ, Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a}) = E ^ a :=
    fun a ↦ ofIdealTop_span_pow s a
  have key : ∀ i, E ^ a i * cobordantControlledTransform σ s (ℐ i) (a i) = (ℐ i).comap σ := by
    intro i
    have hc := Stacks.Divisors.isEffectiveCartierDivisor_pow hs (a i)
    have h1 : cobordantControlledTransform σ s (ℐ i) (a i) =
        ((ℐ i).comap σ).colon (E ^ a i) (fg_ideal_of_isEffectiveCartierDivisor _ hc) := by
      show Resolution.idealColon _ _ = _
      rw [hE]
      exact Scheme.IdealSheafData.ofIdeals_ideal (((ℐ i).comap σ).colon (E ^ a i) _)
    rw [h1]
    exact mul_colon_eq_of_isEffectiveCartierDivisor _ _ hc (by rw [← hE]; exact h i)
  have hcomap : (⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c), ∏ i, ℐ i ^ l i).comap σ =
      E ^ c * ⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c),
        ∏ i, cobordantControlledTransform σ s (ℐ i) (a i) ^ l i := by
    rw [comap_iSup_sheaf, mul_iSup_sheaf]
    refine iSup_congr fun l ↦ ?_
    rw [comap_iSup_sheaf, mul_iSup_sheaf]
    refine iSup_congr fun hl ↦ ?_
    rw [comap_prod_sheaf]
    simp only [comap_pow_sheaf]
    rw [← hl, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← key i, mul_pow, ← pow_mul, mul_comm (a i)]
  show Resolution.idealColon _ _ = _
  rw [hE, hcomap,
    idealColon_mul_cancel_left' _ _ (Stacks.Divisors.isEffectiveCartierDivisor_pow hs c)]

private lemma isRegular_of_flat {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Flat) {x : A} (hx : IsRegular x) : IsRegular (φ x) := by
  algebraize [φ]
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.1 hφ
  have h1 : IsSMulRegular A x := Module.IsTorsionFree.isSMulRegular hx
  have h2 : IsSMulRegular B (algebraMap A B x) := IsSMulRegular.of_flat h1
  have h3 : IsLeftRegular (φ x) := h2
  exact isLeftRegular_iff_isRegular.mp h3

private lemma isRegular_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {x : A} (hx : IsRegular x) : IsRegular (e x) := by
  have h : IsLeftRegular (e x) := by
    intro u v h
    have : x * e.symm u = x * e.symm v := by
      apply e.injective; simpa using h
    simpa using congrArg e (hx.left this)
  exact isLeftRegular_iff_isRegular.mp h

private lemma restrict_comp_apply' {X : Scheme.{u}} {A B C : X.Opens} (f : A ⟶ B) (g : B ⟶ C)
    (x : Γ(X, C)) :
    X.presheaf.map f.op (X.presheaf.map g.op x) = X.presheaf.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp]; rfl

private lemma topIso_hom_ι_appTop' {W' : Scheme.{u}} (V : W'.Opens) (s : Γ(W', ⊤)) :
    V.topIso.hom (V.ι.appTop s) = W'.presheaf.map (homOfLE le_top).op s := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (restrict_comp_apply' _ _ s).trans (by
    congr 2)

/-- On a cobordant blow-up, the exceptional coordinate `s` is a non-zero-divisor: it generates an
effective Cartier divisor. -/
private theorem isEffectiveCartierDivisor_ofIdealTop_span {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})) := by
  refine Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := σ x) (U := (⊤ : W.Opens)) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := σ ⁻¹ᵁ U) hxU
  refine ⟨V, hV, hxV, W'.presheaf.map (homOfLE le_top).op s, ?_, ?_⟩
  · obtain ⟨j, hj, -, -, ⟨y, hy, hys⟩, -⟩ := hσ.exists_chart ⟨U, hU⟩
    have hyreg : IsRegular y := by
      have : IsLeftRegular y := fun a b hab ↦ Subtype.ext (by
        have := congrArg Subtype.val hab
        simp only [Subalgebra.coe_mul, hy] at this
        exact ((isUnit_T (R := Γ(W, U)) 1).mul_right_inj).1 this)
      exact isLeftRegular_iff_isRegular.mp this
    haveI : IsAffine V.toScheme := hV
    haveI := hj
    haveI : IsOpenImmersion (W'.homOfLE hVU) := instIsOpenImmersionHomOfLE W' hVU
    haveI : IsOpenImmersion (W'.homOfLE hVU ≫ j) := inferInstance
    haveI : Flat (W'.homOfLE hVU ≫ j) := inferInstance
    have hx' : IsRegular ((Scheme.ΓSpecIso (.of _)).inv.hom y) :=
      isRegular_of_ringEquiv (Scheme.ΓSpecIso (.of _)).symm.commRingCatIsoToRingEquiv hyreg
    have hg := isRegular_of_flat _ (Scheme.Hom.flat_appTop (W'.homOfLE hVU ≫ j)) hx'
    have h1 : (W'.homOfLE hVU ≫ j).appTop.hom ((Scheme.ΓSpecIso (.of _)).inv.hom y) =
        V.ι.appTop s := by
      have e := congrArg (fun F ↦ F.appTop.hom s) (W'.homOfLE_ι hVU)
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hys]
      exact e
    rw [h1] at hg
    have := isRegular_of_ringEquiv V.topIso.commRingCatIsoToRingEquiv hg
    rw [← topIso_hom_ι_appTop']
    exact this
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

/-- On a cobordant blow-up for which every `ℐ i` is `a i`-admissible, the controlled transform of
the homogenized sum is the homogenized sum of the controlled transforms. -/
private theorem step {k : Type u} [Field k] {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)}
    {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {ι : Type v} [Fintype ι] (c : ℕ)
    (ℐ : ι → W.IdealSheafData) (a : ι → ℕ) (h : ∀ i, IsAdmissibleFor K d (ℐ i) (a i)) :
    cobordantControlledTransform σ s (⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c), ∏ i, ℐ i ^ l i) c =
      ⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c),
        ∏ i, cobordantControlledTransform σ s (ℐ i) (a i) ^ l i :=
  step_aux σ s (isEffectiveCartierDivisor_ofIdealTop_span hσ) c ℐ a
    fun i ↦ hσ.comap_le_ofIdealTop_span_pow (h i)

/-- Every step of `S` is admissible for the running ideals of `(ℐ, a)`. -/
private def StepsAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → W.IdealSheafData → ℕ → Prop
  | .nil _, _, _ => True
  | .snoc S K d _ _ _ _ _ _ _ _ _ _ _, ℐ, a =>
      StepsAdmissible S ℐ a ∧ IsAdmissibleFor K d (S.transform ℐ a) a

private theorem stepsAdmissible_of_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {ℐ' : X.IdealSheafData}
    (h : S.IsAdmissible ℐ a ℐ') : ℐ' = S.transform ℐ a ∧ StepsAdmissible S ℐ a := by
  induction h with
  | nil hW => exact ⟨rfl, trivial⟩
  | snoc h hadm ih =>
    obtain ⟨rfl, h2⟩ := ih
    exact ⟨rfl, h2, hadm⟩

namespace MarkedIdeal

private theorem homogenizedSum_transform_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ι : Type v} [Fintype ι]
    (c : ℕ) (𝔞 : ι → MarkedIdeal W) (S : CobordantSequence sB DB f DW n X fX DX act s)
    (h𝔞 : ∀ i, StepsAdmissible S (𝔞 i).I (𝔞 i).m) :
    S.transform (⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, (𝔞 i).I ^ l i) c =
      ⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c),
        ∏ i, CobordantSequence.transform S (𝔞 i).I (𝔞 i).m ^ l i := by
  revert h𝔞
  induction S with
  | nil hW => intro _; rfl
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    intro hA
    obtain ⟨inst, -, hblow⟩ := id hb
    have := step hblow c (fun i ↦ S.transform (𝔞 i).I (𝔞 i).m) (fun i ↦ (𝔞 i).m)
      (fun i ↦ (hA i).2)
    show cobordantControlledTransform σ t _ c = _
    rw [ih (fun i ↦ (hA i).1)]
    exact this

/-- Let `S` be a cobordant sequence on `W` which is `𝔞 i`-admissible for every `i` and
admissible for the homogenized sum `Σ_c(𝔞)`. Then the transform of `Σ_c(𝔞)` along `S` is the
homogenized sum of weight `c` of the transforms of the `𝔞 i`:
`S^c(Σ_c((ℐ_i, a_i)_i)) = Σ_c((S^c(ℐ_i, a_i))_i)`. -/
@[mmp "lem_tzn1_mk_sum_transform"]
public theorem homogenizedSum_transform {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ι : Type v} [Fintype ι]
    (c : ℕ) (𝔞 : ι → MarkedIdeal W) (S : CobordantSequence sB DB f DW n X fX DX act s)
    (h𝔞 : ∀ i, (𝔞 i).IsAdmissible S) (hsum : (homogenizedSum c 𝔞).IsAdmissible S) :
    (homogenizedSum c 𝔞).transform S = homogenizedSum c (fun i ↦ (𝔞 i).transform S) := by
  have hA : ∀ i, StepsAdmissible S (𝔞 i).I (𝔞 i).m := fun i ↦
    (h𝔞 i).elim fun _ h ↦ (stepsAdmissible_of_isAdmissible h).2
  exact congrArg (fun J ↦ (⟨J, c⟩ : MarkedIdeal X)) (homogenizedSum_transform_aux c 𝔞 S hA)

end MarkedIdeal

end MMP

end
