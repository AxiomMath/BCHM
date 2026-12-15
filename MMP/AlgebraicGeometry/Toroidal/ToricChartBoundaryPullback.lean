module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Singularities.Snc.ChartUnlabelledComponents
public import MMP.AlgebraicGeometry.Morphisms.Flat.PreimageGenericPoint
public import MMP.AlgebraicGeometry.Toric.Smooth.PolynomialLocalization
public import MMP.Analysis.Convex.RationalCone.HullBasisToricMonoid
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial

/-!
# The pulled-back boundary on a toric chart

Let `(B, D_B = ∑_{i ∈ I} D_i)` be an snc pair and `(q : V → B, b', z, i)` an snc chart with `n`
coordinates. Let `u_1, …, u_n` be a basis of `ℤ^n` with dual basis `u_1^*, …, u_n^*`, let
`r ≤ n` with `u_1, …, u_r ∈ ℕ^n`, let `τ' = cone(u_1, …, u_r) ⊆ ℝ^n_{≥ 0}` and let
`s_l = χ^{u_l^*}` on `X_{τ'}`. Form the fibre product `Y = X_{τ'} ×_{𝔸^n} V` of the toric
morphism `X_{τ'} → 𝔸^n` and of `z : V → 𝔸^n`, with projections `y : Y → X_{τ'}` and
`pr_V : Y → V`. Then for every component `D_α` of `D_B`
`(q ∘ pr_V)^* D_α = ∑_{l ≤ r} ⟨e_α^*, ι(u_l)⟩ div(s_l ∘ y)`,
where `ι : ℤ^n → ℤ^I` is `e_j ↦ e_{i(j)}`.

Indeed `z_j ∘ pr_V = χ^{e_j^*} ∘ y = ∏_l (s_l ∘ y)^{⟨e_j^*, u_l⟩}`, the `s_l`, `l > r`, are units
on `X_{τ'}`, and `q^* D_{i(j)} = div(z_j)`; a component that is not a label misses `q(V)`.

## Main results

* `IsSNCChart.exists_isPullback_single_eq_sum_principalDivisor`: the pull-back of a component
  `D_α` of `D_B` along `q ∘ pr_V` is `∑_{l ≤ r} ⟨e_α^*, ι(u_l)⟩ div(s_l ∘ y)`.

## Implementation notes

* The toric morphism `X_{τ'} → 𝔸^n = X_{ℝ^n_{≥0}}` of the identity of `ℤ^n` is the morphism
  `AffineSpace.homOfVector` with coordinates the characters `t_j = χ^{e_j^*}`, `e_j^*` the
  `j`-th coordinate function `LinearMap.proj j`; these lie in `k[P_{τ'}]` because
  `τ' ⊆ ℝ^n_{≥0}`, that is, `u_1, …, u_r ∈ ℕ^n`. The characters `t_j` and `s_l` are
  arguments characterised by their defining equations, and the indices `l ≤ r` are `Fin r`,
  embedded in `Fin n` by `Fin.castLE`.
* The fibre product is any scheme `Y` with a pullback square
  (`CategoryTheory.IsPullback`), not only the chosen `CategoryTheory.Limits.pullback`.
* The pull-back is `Mori.Divisor.IsPullback`, which needs the schemes to be locally Noetherian
  and normal and the morphism to send the generic point of every component of `Y` outside
  `Supp D_α`; the principal divisor `Mori.principalDivisor` needs `Y` quasi-compact. These
  facts hold here and are part of the conclusion, as is the unit of `K(Y)` whose principal
  divisor is `div(s_l ∘ y)`: the rational function `φ_l` whose component along every
  irreducible component of `Y` is the germ of `s_l ∘ y` at its generic point.
* The component `D_α`, `α ∈ I`, is a prime divisor `E ∈ D_B.support`, regarded as the divisor
  `Finsupp.single E 1`. With `ι(e_j) = e_{i(j)}`, the pairing `⟨e_E^*, ι(u_l)⟩` is
  `∑_{j : i(j) = E} (u_l)_j`.
* The base point of the chart is not assumed to be closed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-! ### Auxiliary results -/

private theorem exists_inst_B {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) :
    ∃ (h1 : IsLocallyNoetherian B) (h2 : IsNormal B),
      @HasPrincipalLocalEquations B h1 h2 := by
  haveI := hD.isVariety
  haveI : LocallyOfFinitePresentation sB :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sB)).mpr inferInstance
  have hsm : Smooth sB := (isSmoothScheme_iff sB).mp hD.isSmoothScheme
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hD.isVariety, hsm⟩
  obtain ⟨-, hloc, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB
  exact ⟨_, _, hloc⟩

private theorem Y_props {X V Y S : Scheme.{u}} {k : Type u} [Field k] (sX : X ⟶ Spec (.of k))
    [Smooth sX] [CompactSpace X]
    (y : Y ⟶ X) (pV : Y ⟶ V) (t : X ⟶ S) (z : V ⟶ S) [Smooth z] [QuasiCompact z]
    (hY : IsPullback y pV t z) :
    ∃ (_ : Smooth y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y), True := by
  haveI : Smooth y := MorphismProperty.of_isPullback (P := @Smooth) hY.flip ‹_›
  haveI : QuasiCompact y := MorphismProperty.of_isPullback (P := @QuasiCompact) hY.flip ‹_›
  haveI : Smooth (y ≫ sX) := inferInstance
  haveI : LocallyOfFiniteType (y ≫ sX) := inferInstance
  exact ⟨inferInstance, LocallyOfFiniteType.isLocallyNoetherian (f := y ≫ sX),
    isNormal_of_smooth_over_field (y ≫ sX), QuasiCompact.compactSpace_of_compactSpace y, trivial⟩

private theorem coeff_sum_principalDivisor_eq_length {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {r : ℕ} (a : Fin r → Γ(Y, ⊤))
    (φ : Fin r → (RationalFunctions Y)ˣ)
    (hφ : ∀ l Z, (φ l : RationalFunctions Y) Z =
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (a l))
    (c : Fin r → ℕ) (ν : Γ(Y, ⊤)ˣ) (w : Γ(Y, ⊤)) (hw : w = ν * ∏ l, a l ^ c l)
    (Q : Mori.PrimeDivisor Y) :
    (∑ l, (c l : ℤ) • principalDivisor (φ l)) Q =
      ((Module.length (Y.presheaf.stalk Q.genericPoint)
        (Y.presheaf.stalk Q.genericPoint ⧸
          Ideal.span {Y.presheaf.germ ⊤ Q.genericPoint trivial w})).toNat : ℤ) := by
  classical
  set z := componentGenericPoint Y Q.component with hz
  let νz : (Y.presheaf.stalk z)ˣ :=
    Units.map (Y.presheaf.germ ⊤ z trivial).hom.toMonoidHom ν
  let u : Fin r → (Y.presheaf.stalk z)ˣ := fun l =>
    Units.map (RationalFunctions.component Y Q.component).toMonoidHom (φ l)
  let v : (Y.presheaf.stalk z)ˣ := νz * ∏ l, u l ^ c l
  have hv : (v : Y.presheaf.stalk z) = (Y.presheaf.germ ⊤ z trivial).hom w := by
    rw [hw]
    simp only [v, νz, u, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, map_mul,
      map_prod, map_pow]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    congr 1
    exact hφ l Q.component
  set t : Q.localRing := (Y.presheaf.germ ⊤ Q.genericPoint trivial).hom w with ht
  have hcomp : Q.toComponent.hom t = (v : Y.presheaf.stalk z) := by
    rw [hv]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply ..
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcomp
    exact v.ne_zero hcomp.symm
  have h1 := Q.valuation_eq_exp_ordUnit v
  rw [← hcomp, valuation_toComponent_eq_length Q ht0] at h1
  have h2 := WithZero.exp_injective h1
  have hν : Q.ordUnit νz = 0 := by
    refine Q.ordUnit_eq_zero_of_isUnit (a := (Y.presheaf.germ ⊤ Q.genericPoint trivial).hom ν)
      (ν.isUnit.map _) ?_
    exact TopCat.Presheaf.germ_stalkSpecializes_apply ..
  have h3 : Q.ordUnit v = ∑ l, (c l : ℤ) * Q.ord (φ l) := by
    have hu : ∀ l, Q.ordUnit (u l ^ c l) = (c l : ℤ) * Q.ord (φ l) := by
      intro l
      have := Q.ordUnit_zpow (u l) (c l)
      simpa [Q.ord_eq_ordUnit, u] using this
    have hprod : ∀ s : Finset (Fin r), Q.ordUnit (∏ l ∈ s, u l ^ c l) =
        ∑ l ∈ s, (c l : ℤ) * Q.ord (φ l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ordUnit_mul, ih, hu]
    rw [PrimeDivisor.ordUnit_mul, hν, hprod, zero_add]
  change _ = ((Module.length Q.localRing (Q.localRing ⧸ Ideal.span {t})).toNat : ℤ)
  rw [h2, h3]
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

private theorem ne_zero_of_isField {K B : Type*} [CommRing K] [CommRing B] [Nontrivial B]
    (hK : IsField K) (f : K →+* B) {a : K} (ha : a ≠ 0) : f a ≠ 0 := by
  obtain ⟨b, hb⟩ := hK.mul_inv_cancel ha
  intro h0
  have : f a * f b = 1 := by rw [← map_mul, hb, map_one]
  rw [h0, zero_mul] at this
  exact zero_ne_one this

private theorem germ_appTop_ne_zero {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian Y]
    [IsNormal Y] (y : Y ⟶ X) [Flat y] {s : Γ(X, ⊤)} (hs : s ≠ 0) (Z : irreducibleComponents Y) :
    (Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial).hom (y.appTop s) ≠ 0 := by
  have hmax : Maximal (fun W : Set Y => IsIrreducible W ∧ W ⊆ y.base ⁻¹' (Set.univ : Set X)) Z.1 :=
    ⟨⟨Z.2.1, Set.subset_univ _⟩, fun W hW hle => Z.2.2 hW.1 hle⟩
  have hη : IsGenericPoint (genericPoint X) (Set.univ : Set X) := by
    simpa using genericPoint_spec X
  have hyZ := Flat.apply_eq_of_isGenericPoint_of_maximal y hη hmax
    (isGenericPoint_componentGenericPoint Y Z)
  have hfield : ∀ p : X, p = genericPoint X → IsField (X.presheaf.stalk p) := by
    rintro p rfl
    exact (inferInstance : Field X.functionField).toIsField
  have hgerm : ∀ p : X, p = genericPoint X → (X.presheaf.germ ⊤ p trivial).hom s ≠ 0 := by
    intro p _ h
    exact hs (germ_injective_of_isIntegral X (U := ⊤) p trivial (by simpa using h))
  have key := Scheme.Hom.germ_stalkMap_apply y ⊤ (componentGenericPoint Y Z) trivial s
  have hne := ne_zero_of_isField (hfield _ hyZ) (y.stalkMap (componentGenericPoint Y Z)).hom
    (hgerm _ hyZ)
  intro h0
  apply hne
  rw [key]
  exact h0

private theorem exists_unit_rationalFunctions {Y : Scheme.{u}} [IsReduced Y] (a : Γ(Y, ⊤))
    (ha : ∀ Z : irreducibleComponents Y,
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial a ≠ 0) :
    ∃ φ : (RationalFunctions Y)ˣ, ∀ Z, (φ : RationalFunctions Y) Z =
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial a := by
  have h : IsUnit (fun Z => Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial a :
      RationalFunctions Y) := Pi.isUnit_iff.mpr fun Z => by
    obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk Y Z).mul_inv_cancel (ha Z)
    exact IsUnit.of_mul_eq_one b hb
  exact ⟨h.unit, fun Z => rfl⟩

private theorem of'_mem_iff {k : Type*} [Field k] {M : Type*} [AddCommMonoid M]
    (P : AddSubmonoid M) (m : M) :
    AddMonoidAlgebra.of' k M m ∈ supportedSubalgebra k P ↔ m ∈ P := by
  classical
  simp [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply]

private theorem isDomain_supportedSubalgebra {k : Type*} [Field k] {n : ℕ}
    (P : AddSubmonoid (Module.Dual ℤ (Fin n → ℤ))) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    IsDomain (supportedSubalgebra k P) := by
  haveI : IsDomain (AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) :=
    (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b.dualBasis).2.2.1
  infer_instance

private theorem of'_prod_mul_of' {k : Type*} [CommSemiring k] {M : Type*} [AddCommMonoid M]
    {ι : Type*} (s : Finset ι) (f : ι → M) (c : ι → ℕ) (w : M) :
    (∏ l ∈ s, AddMonoidAlgebra.of' k M (f l) ^ c l) * AddMonoidAlgebra.of' k M w =
      AddMonoidAlgebra.of' k M (∑ l ∈ s, c l • f l + w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, ih]
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one, add_assoc]

private theorem exists_unit_decomp {k : Type*} [Field k] {n r : ℕ} (hr : r ≤ n)
    (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hu : ∀ l : Fin n, (l : ℕ) < r → ∀ j, 0 ≤ u l j)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r})) (j : Fin n)
    (hp : AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j) ∈
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))))
    (hd : ∀ l, AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l) ∈
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) :
    ∃ ω : (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))))ˣ,
      (⟨_, hp⟩ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) =
      (∏ l : Fin r, (⟨_, hd (Fin.castLE hr l)⟩ : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) ^ (u (Fin.castLE hr l) j).toNat) * ω := by
  classical
  subst hτ'
  have hP := coe_toricMonoid_hull_basis (𝕜 := ℝ) u {l : Fin n | (l : ℕ) < r}
  set W : Module.Dual ℤ (Fin n → ℤ) :=
    ∑ l : Fin n, (if (l : ℕ) < r then (0 : ℤ) else u l j) • u.dualBasis l with hW
  have hWmem : W ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) ''
        {l : Fin n | (l : ℕ) < r}) : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
    have : W ∈ {m | ∃ a : Fin n → ℤ, (∀ i ∈ {l : Fin n | (l : ℕ) < r}, 0 ≤ a i) ∧
        m = ∑ i, a i • u.dualBasis i} :=
      ⟨_, fun i hi => by simp [Set.mem_setOf_eq.mp hi], rfl⟩
    rw [← hP] at this
    exact this
  have hWneg : -W ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) ''
        {l : Fin n | (l : ℕ) < r}) : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
    have : -W ∈ {m | ∃ a : Fin n → ℤ, (∀ i ∈ {l : Fin n | (l : ℕ) < r}, 0 ≤ a i) ∧
        m = ∑ i, a i • u.dualBasis i} :=
      ⟨fun l => -(if (l : ℕ) < r then (0 : ℤ) else u l j),
        fun i hi => by simp [Set.mem_setOf_eq.mp hi], by simp [hW, Finset.sum_neg_distrib]⟩
    rw [← hP] at this
    exact this
  refine ⟨⟨⟨_, (of'_mem_iff _ _).2 hWmem⟩, ⟨_, (of'_mem_iff _ _).2 hWneg⟩, ?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  · apply Subtype.ext
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  · apply Subtype.ext
    have e1 : (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) = ∑ l, (u l j) • u.dualBasis l := by
      simpa [Module.Basis.coe_dualBasis] using (u.sum_dual_apply_smul_coord (LinearMap.proj j)).symm
    have e2 : ∑ l : Fin n, (u l j) • u.dualBasis l =
        ∑ l : Fin n, (if (l : ℕ) < r then u l j else 0) • u.dualBasis l + W := by
      rw [hW, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    have e3 : ∑ l : Fin n, (if (l : ℕ) < r then u l j else 0) • u.dualBasis l =
        ∑ l : Fin r, (u (Fin.castLE hr l) j).toNat • u.dualBasis (Fin.castLE hr l) := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => (l : ℕ) < r)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun l : Fin n => ¬ (l : ℕ) < r))
        (fun l hl => by simp [(Finset.mem_filter.mp hl).2]), add_zero]
      refine Finset.sum_nbij (Fin.castLE hr) (fun l _ => by simp) (fun a _ b _ h => ?_)
        (fun l hl => ?_) (fun l _ => ?_)
      · exact Fin.castLE_injective hr h
      · refine ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩
      · have := hu (Fin.castLE hr l) (by simp) j
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le this
        simp [hm, natCast_zsmul]
    have h1 : (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) =
        ∑ l : Fin r, (u (Fin.castLE hr l) j).toNat • u.dualBasis (Fin.castLE hr l) + W := by
      rw [e1, e2, e3]
    have := of'_prod_mul_of' (k := k) (Finset.univ : Finset (Fin r))
      (fun l => u.dualBasis (Fin.castLE hr l)) (fun l => (u (Fin.castLE hr l) j).toNat) W
    rw [← h1] at this
    simpa using this.symm

private theorem stalk_comap_ofIdealTop_span {V Y : Scheme.{u}} [IsAffine V] (pV : Y ⟶ V)
    (z0 : Γ(V, ⊤)) (x : Y) :
    IdealSheafData.stalk ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})).comap pV) x =
      Ideal.span {Y.presheaf.germ ⊤ x trivial (pV.appTop z0)} := by
  have h := MMP.stalk_comap_eq_span (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})) pV
    ⟨⊤, isAffineOpen_top V⟩ (s := z0) (by
      rw [Scheme.IdealSheafData.ofIdealTop_ideal]; simp) (z := x) trivial
  exact h

private theorem isPullback_single_labelled {B V Y : Scheme.{u}} [IsLocallyNoetherian B]
    [IsNormal B] (hB : HasPrincipalLocalEquations B) [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [IsAffine V]
    (q : V ⟶ B) (pV : Y ⟶ V) (P : Mori.PrimeDivisor B) (z0 : Γ(V, ⊤))
    (hq : P.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0}))
    {r : ℕ} (a : Fin r → Γ(Y, ⊤)) (φ : Fin r → (RationalFunctions Y)ˣ)
    (hφ : ∀ l Z, (φ l : RationalFunctions Y) Z =
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (a l))
    (ha : ∀ l Z, Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (a l) ≠ 0)
    (c : Fin r → ℕ) (ν : Γ(Y, ⊤)ˣ) (hw : pV.appTop z0 = ν * ∏ l, a l ^ c l) :
    ∃ hE : ∀ Z : irreducibleComponents Y, (pV ≫ q) (componentGenericPoint Y Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B),
      Divisor.IsPullback (pV ≫ q) (Finsupp.single P 1) hE
        (∑ l, (c l : ℤ) • principalDivisor (φ l)) := by
  have hstalk : ∀ x : Y, IdealSheafData.stalk (P.idealSheaf.comap (pV ≫ q)) x =
      Ideal.span {Y.presheaf.germ ⊤ x trivial (pV.appTop z0)} := by
    intro x
    rw [Scheme.IdealSheafData.comap_comp, hq]
    exact stalk_comap_ofIdealTop_span pV z0 x
  have hne : ∀ Z : irreducibleComponents Y,
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (pV.appTop z0) ≠ 0 := by
    intro Z
    haveI := (RationalFunctions.isField_stalk Y Z).isDomain
    rw [hw]
    simp only [map_mul, map_prod, map_pow]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l Z))
    exact (ν.isUnit.map _).ne_zero
  have hE : ∀ Z : irreducibleComponents Y, (pV ≫ q) (componentGenericPoint Y Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B) := by
    intro Z hmem
    rw [DivisorWithCoeffs.mem_supp_iff] at hmem
    obtain ⟨P', hP', hx⟩ := hmem
    have hPP : P' = P := by
      by_contra hne'
      apply hP'
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, hne']
    subst hPP
    have hsupp : componentGenericPoint Y Z ∈ (P'.idealSheaf.comap (pV ≫ q)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hx
    have htop : IdealSheafData.stalk (P'.idealSheaf.comap (pV ≫ q)) (componentGenericPoint Y Z)
        = ⊤ := by
      rw [hstalk, Ideal.span_singleton_eq_top]
      obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk Y Z).mul_inv_cancel (hne Z)
      exact IsUnit.of_mul_eq_one b hb
    exact (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mp htop hsupp
  refine ⟨hE, isPullback_single_of_comap hB (pV ≫ q) P hE _ fun Q => ?_⟩
  rw [hstalk]
  exact coeff_sum_principalDivisor_eq_length a φ hφ c ν _ hw Q

private theorem isPullback_single_unlabelled {B V Y : Scheme.{u}} [IsLocallyNoetherian B]
    [IsNormal B] (hB : HasPrincipalLocalEquations B) [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y]
    (q : V ⟶ B) (pV : Y ⟶ V) (P : Mori.PrimeDivisor B) (hq : q.base ⁻¹' P.support = ∅) :
    ∃ hE : ∀ Z : irreducibleComponents Y, (pV ≫ q) (componentGenericPoint Y Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B),
      Divisor.IsPullback (pV ≫ q) (Finsupp.single P 1) hE (0 : Divisor Y) := by
  have hnot : ∀ y : Y, y ∉ (P.idealSheaf.comap (pV ≫ q)).support := by
    intro y hy
    rw [Scheme.IdealSheafData.support_comap] at hy
    have : pV.base y ∈ q.base ⁻¹' P.support := hy
    rw [hq] at this
    exact this
  have hE : ∀ Z : irreducibleComponents Y, (pV ≫ q) (componentGenericPoint Y Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B) := by
    intro Z hmem
    rw [DivisorWithCoeffs.mem_supp_iff] at hmem
    obtain ⟨P', hP', hx⟩ := hmem
    have hPP : P' = P := by
      by_contra hne'
      apply hP'
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, hne']
    subst hPP
    apply hnot (componentGenericPoint Y Z)
    rw [Scheme.IdealSheafData.support_comap]
    exact hx
  refine ⟨hE, isPullback_single_of_comap hB (pV ≫ q) P hE _ fun Q => ?_⟩
  rw [(IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr (hnot _)]
  exact (length_quotient_top_toNat _).symm

private theorem map_decomp {R Γ : Type*} [CommRing R] [CommRing Γ] (ι : R →+* Γ) {r : ℕ}
    (e : R) (x : Fin r → R) (c : Fin r → ℕ) (ω : Rˣ) (h : e = (∏ l, x l ^ c l) * ω) (t : Γ)
    (s : Fin r → Γ) (ht : t = ι e) (hs : ∀ l, s l = ι (x l)) :
    t = (∏ l, s l ^ c l) * (Units.map ι.toMonoidHom ω : Γˣ) := by
  rw [ht, h, map_mul, map_prod]
  simp [hs]

private theorem appTop_eq_of_isPullback {X Y V S : Scheme.{u}} {n : Type u} {y : Y ⟶ X}
    {pV : Y ⟶ V} {f₁ : X ⟶ S} {f₂ : V ⟶ S} {t : n → Γ(X, ⊤)} {z : n → Γ(V, ⊤)}
    (hY : IsPullback y pV (AffineSpace.homOfVector f₁ t) (AffineSpace.homOfVector f₂ z)) (j : n) :
    pV.appTop (z j) = y.appTop (t j) := by
  have := congrArg (fun f : Y ⟶ AffineSpace n S => f.appTop (AffineSpace.coord S j))
    hY.toCommSq.w
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
    AffineSpace.homOfVector_appTop_coord] at this
  exact this.symm

open MvPolynomial in
private theorem smooth_toric_structure {k : Type u} [Field k] {n r : ℕ}
    (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r})) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))))))) := by
  classical
  have hS : ((Finset.univ.filter fun l : Fin n => (l : ℕ) < r : Finset (Fin n)) : Set (Fin n)) =
      {l : Fin n | (l : ℕ) < r} := by ext; simp
  have hτ'' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' ↑(Finset.univ.filter fun l : Fin n => (l : ℕ) < r)) := by
    rw [hS]; exact hτ'
  subst hτ''
  set s : Finset (Fin n) := Finset.univ.filter fun l : Fin n => (l : ℕ) < r with hs
  have hloc := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ) u s
  set R := supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' ↑s) :
          _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) with hR
  have hmem : ∀ i : Fin n, AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis i) ∈
      R := by
    intro i
    rw [hR, of'_mem_iff, ← SetLike.mem_coe, coe_toricMonoid_hull_basis (𝕜 := ℝ) u]
    exact ⟨fun j => if j = i then 1 else 0,
      fun j _ => by by_cases h : j = i <;> simp [h], by simp [Finset.sum_ite_eq']⟩
  let φ : MvPolynomial (Fin n) k →ₐ[k] R :=
    aeval (fun i => ⟨AddMonoidAlgebra.of' k _ (u.dualBasis i), hmem i⟩)
  letI : Algebra (MvPolynomial (Fin n) k) R := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin n) k) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  haveI : Algebra.Smooth (MvPolynomial (Fin n) k) R :=
    Algebra.Smooth.of_isLocalization_Away (∏ i ∈ sᶜ, X i : MvPolynomial (Fin n) k)
  haveI : Algebra.Smooth k (MvPolynomial (Fin n) k) := inferInstance
  haveI : Algebra.Smooth k R := Algebra.Smooth.comp k (MvPolynomial (Fin n) k) R
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

set_option maxHeartbeats 800000 in
open Classical in
/-- **The pulled-back boundary on a toric chart.** Let `(q, b', z, i)` be an snc chart of the snc
pair `(B, D)` with `n` coordinates, `u` a basis of `ℤ^n` whose first `r` vectors lie in `ℕ^n`,
`τ' = cone(u_l : l < r)`, `t_j = χ^{e_j^*}` and `s_l = χ^{u_l^*}` on `X_{τ'}`, and
`Y = X_{τ'} ×_{𝔸^n} V` the fibre product of `(t_j)_j` and `z`, with projections `y` and `pV`.
Then `B` and `Y` are locally Noetherian and normal, `Y` is quasi-compact, and with
`φ_l ∈ K(Y)^×` the rational function `s_l ∘ y`, for every component `E` of `D` the pull-back of
`E` along `q ∘ pr_V` is `∑_{l < r} (∑_{j : i(j) = E} (u_l)_j) div(φ_l)`. -/
@[mmp "lem_tsr_ak_toric_chart_divisors"]
public theorem IsSNCChart.exists_isPullback_single_eq_sum_principalDivisor
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Divisor B}
    (hD : IsSNCPair sB D) {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i)
    {r : ℕ} (hr : r ≤ n) (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hu : ∀ l : Fin n, (l : ℕ) < r → ∀ j, 0 ≤ u l j)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}))
    (t : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (ht : ∀ j, t j = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp
        intro l hl
        exact_mod_cast hu l hl j⟩)
    (s : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (hs : ∀ l, s l = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩)
    {Y : Scheme.{u}} (y : Y ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) (pV : Y ⟶ V)
    (hY : CategoryTheory.IsPullback y pV
      (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        fun j : ULift.{u} (Fin n) ↦ t j.down)
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down)) :
    ∃ (_ : IsLocallyNoetherian B) (_ : IsNormal B) (_ : IsLocallyNoetherian Y)
      (_ : CompactSpace Y) (_ : IsNormal Y)
      (φ : Fin r → (RationalFunctions Y)ˣ),
      (∀ l Z, (φ l : RationalFunctions Y) Z =
        Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial
          (y.appTop (s (Fin.castLE hr l)))) ∧
      ∀ E ∈ D.support, ∃ hE : ∀ Z, (pV ≫ q) (componentGenericPoint Y Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single E 1 : Divisor B),
        Divisor.IsPullback (pV ≫ q) (Finsupp.single E 1 : Divisor B) hE
          (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = E then u (Fin.castLE hr l) j else 0) •
            principalDivisor (φ l)) := by
  obtain ⟨hBn, hBnorm, hloc⟩ := exists_inst_B hD
  haveI := hBn
  haveI := hBnorm
  haveI := hc.isAffine
  haveI hzs := hc.smooth
  haveI hsX := smooth_toric_structure (k := k) u τ' hτ'
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) := isDomain_supportedSubalgebra _ u
  obtain ⟨hysm, hYn, hYnorm, hYc, -⟩ := Y_props
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))))
    y pV _ _ hY
  refine ⟨hBn, hBnorm, hYn, hYc, hYnorm, ?_⟩
  haveI := hysm
  haveI := hYn
  haveI := hYnorm
  haveI := hYc
  have hinj : Function.Injective (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv).1
  have hs0 : ∀ l, s l ≠ 0 := by
    intro l h0
    rw [hs l] at h0
    have := hinj (h0.trans (map_zero _).symm)
    have h2 := congrArg Subtype.val this
    simp [AddMonoidAlgebra.of'_apply] at h2
  have ha : ∀ (l : Fin r) (Z : irreducibleComponents Y),
      Y.presheaf.germ ⊤ (componentGenericPoint Y Z) trivial (y.appTop (s (Fin.castLE hr l))) ≠ 0 :=
    fun l Z => germ_appTop_ne_zero y (hs0 _) Z
  choose φ hφ using fun l : Fin r =>
    exists_unit_rationalFunctions (y.appTop (s (Fin.castLE hr l))) (ha l)
  refine ⟨φ, hφ, ?_⟩
  intro E hE
  by_cases hlab : ∃ j, (i j).1 = E
  · obtain ⟨j₀, rfl⟩ := hlab
    obtain ⟨hp, ht'⟩ : ∃ hp, t j₀ = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j₀), hp⟩ :=
      ⟨_, ht j₀⟩
    choose hd hsd using fun l : Fin n => (⟨_, hs l⟩ : ∃ h, s l = (Scheme.ΓSpecIso
      (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), h⟩)
    obtain ⟨ω, hω⟩ := exists_unit_decomp hr u hu τ' hτ' j₀ hp hd
    have ht_dec := map_decomp (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom _ _ _ ω hω (t j₀) (fun l : Fin r =>
      s (Fin.castLE hr l)) ht' (fun l => hsd _)
    have hw : pV.appTop (z j₀) = (Units.map y.appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv.hom.toMonoidHom ω) : Γ(Y, ⊤)ˣ) *
        ∏ l : Fin r, y.appTop (s (Fin.castLE hr l)) ^ (u (Fin.castLE hr l) j₀).toNat := by
      rw [appTop_eq_of_isPullback hY (ULift.up j₀), ht_dec, map_mul, map_prod, mul_comm]
      simp
    obtain ⟨hE', hpb⟩ := isPullback_single_labelled hloc q pV (i j₀).1 (z j₀)
      (hc.comap_idealSheaf j₀) (fun l : Fin r => y.appTop (s (Fin.castLE hr l))) φ hφ ha
      (fun l => (u (Fin.castLE hr l) j₀).toNat) _ hw
    refine ⟨hE', ?_⟩
    have hdiv : (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = (i j₀).1 then
          u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) =
        ∑ l : Fin r, (((u (Fin.castLE hr l) j₀).toNat : ℕ) : ℤ) • principalDivisor (φ l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [Finset.sum_eq_single j₀]
      · have h0 := hu (Fin.castLE hr l) (by simpa using l.isLt) j₀
        simp [Int.toNat_of_nonneg h0]
      · intro j _ hj
        rw [if_neg]
        intro h
        exact hj (hc.injective (Subtype.ext h))
      · simp
    rw [hdiv]
    exact hpb
  · have hlab : ∀ j, (i j).1 ≠ E := fun j h => hlab ⟨j, h⟩
    obtain ⟨hE', hpb⟩ := isPullback_single_unlabelled hloc q pV E
      (hc.preimage_support_eq_empty hE hlab)
    refine ⟨hE', ?_⟩
    have hdiv : (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = E then
          u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Finset.sum_eq_zero (fun j _ => if_neg (hlab j)), zero_smul]
    rw [hdiv]
    exact hpb

end MMP
