module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldAction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldIsField
public import MMP.AlgebraicGeometry.FiberSpace.ContractionFunctionFieldAlgClosed
public import MMP.RingTheory.AdjoinRootBinomialBasis
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.GeneralMember

/-!
# The base function field is algebraically closed in the root field

Let `f : X ⟶ Y` be a dominant morphism of integral schemes with `X` normal, quasi-compact and
locally Noetherian, such that `𝒪_Y ⟶ f_* 𝒪_X` is an isomorphism, and let `(b, φ)` be normalized for
`f` (`IsNormalizedData`). Write `K = k(X)`, `a ∈ K` for the image of `φ` and `L = K[t]/(t^b - a)`
for the root field (`rootFieldAction`), with `ψ` the class of `t`. If `K` contains `b` distinct
`b`-th roots of unity, then the function field `k(Y)`, embedded in `L` through `f^* : k(Y) → k(X)`,
is algebraically closed in `L`: every element of `L` algebraic over `k(Y)` comes from `k(Y)`.

The proof: let `A` be the algebraic closure of `k(Y)` in the field `L`. For each `b`-th root of
unity `g` in `K`, let `σ_g` be the `K`-automorphism of `L` with `σ_g(ψ) = g ψ`. Then `A` is
stable under every `σ_g`, and it contains the roots of unity and `1/b`. Writing
`u = ∑ cᵢ ψⁱ` in the basis `1, ψ, …, ψ^(b-1)`, each `cᵢ ψⁱ = (1/b) ∑_g g⁻ⁱ σ_g(u)` lies in `A`
when `u` does. If `cᵢ ≠ 0` with `0 < i < b`, then `(cᵢ ψⁱ)^b = cᵢ^b φⁱ` lies in `A ∩ k(X)`, which
is `f^* k(Y)` since `k(Y)` is algebraically closed in `k(X)`; then
`(i/b) div(φ) + div(cᵢ) = (1/b) div(f^* (cᵢ^b φⁱ))` is vertical, contradicting the
normalization of `(b, φ)`. Hence `u = c₀ ∈ A ∩ k(X) = f^* k(Y)`.

## Main results

* `IsNormalizedData.exists_algebraMap_eq_of_isAlgebraic_adjoinRoot`: every element of
  `k(X)[t]/(t^b - φ)` algebraic over `k(Y)` is the image of an element of `k(Y)`.

## Implementation notes

Ambro [Ambro2004] works with a klt-trivial fibration of complex varieties, where `f` is a
contraction and `ℂ(X)` contains the group `μ_b` of `b`-th roots of unity. Only the following is
used: the integrality of `X` and `Y`, the normality of `X`, dominance of `f`, the isomorphisms
`f.app U` (that is, `f_* 𝒪_X = 𝒪_Y`), normalization of `(b, φ)`, and that `t^b - 1` splits over
`k(X)` with `b` invertible in `k(X)`, so that `k(X)` contains `b` distinct `b`-th roots of unity.
These replace the complex base field; `b ≠ 0` in `k(X)` forces `b > 0`.

The extension `k(Y) → L` is `AlgebraicGeometry.functionFieldMap f` followed by
`k(X) → L`, the algebra structure `AdjoinRoot` inherits from `k(X)`. "Algebraically closed in
`L`" is stated elementwise: an element of `L` algebraic over `k(Y)` lies in the image of `k(Y)`.
This needs no `Field` structure on `L`; when `L` carries one (by
`IsNormalizedData.isField_adjoinRoot`), it is the equation `algebraicClosure k(Y) L = ⊥` via
`mem_algebraicClosure_iff` and `IntermediateField.mem_bot`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Algebra

open Polynomial

/-- If `X ^ b - 1` splits over a field `K` and `b ≠ 0` in `K`, then `K` contains a primitive
`b`-th root of unity. -/
private theorem exists_isPrimitiveRoot_of_splits {K : Type*} [Field K] {b : ℕ} (hb : (b : K) ≠ 0)
    (hsplit : (Polynomial.X ^ b - 1 : K[X]).Splits) : ∃ ζ : K, IsPrimitiveRoot ζ b := by
  classical
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  haveI : NeZero b := ⟨hb0⟩
  have hsep : (Polynomial.X ^ b - 1 : K[X]).Separable := X_pow_sub_one_separable_iff.mpr hb
  have h2 : (Polynomial.X ^ b - 1 : K[X]) = Polynomial.X ^ b - C 1 := by simp
  have hcard : Multiset.card (nthRoots b (1 : K)) = b := by
    have := hsplit.natDegree_eq_card_roots
    rw [h2] at this
    rw [nthRoots, ← this, natDegree_X_pow_sub_C]
  have hnd : (nthRoots b (1 : K)).Nodup := by
    rw [nthRoots, ← h2]
    exact nodup_roots hsep
  have hfin : (nthRootsFinset b (1 : K)).card = b := by
    rw [nthRootsFinset, Multiset.toFinset_card_of_nodup hnd, hcard]
  let g : nthRootsFinset b (1 : K) → rootsOfUnity b K := fun x =>
      ⟨Units.mk0 x.1 (by
        have := x.2
        rw [mem_nthRootsFinset hb0.bot_lt] at this
        intro h0; rw [h0, zero_pow hb0] at this; exact zero_ne_one this),
       by
        have := x.2
        rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hb0)] at this
        rw [mem_rootsOfUnity]; ext; simpa using this⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun z : rootsOfUnity b K => ((z : Kˣ) : K)) hxy
    simpa [g] using this
  have hle : b ≤ Nat.card (rootsOfUnity b K) := by
    calc b = Nat.card (nthRootsFinset b (1 : K)) := by simp [hfin]
      _ ≤ _ := Nat.card_le_card_of_injective g hinj
  have := HasEnoughRootsOfUnity.of_card_le hle
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot K b

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {b : ℕ} (a : K)

/-- The class `ψ` of `t` in `K[t]/(t^b - a)` satisfies `ψ^b = a`. -/
private theorem root_pow_eq : (AdjoinRoot.root (Polynomial.X ^ b - Polynomial.C a)) ^ b = algebraMap K _ a := by
  have h := AdjoinRoot.mk_self (f := (Polynomial.X ^ b - Polynomial.C a))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [h]; rfl

/-- The `K`-algebra endomorphism of `K[t]/(t^b - a)` sending `ψ` to `g ψ`, for `g ^ b = 1`. -/
private noncomputable def scaleRoot (g : K) (hg : g ^ b = 1) :
    AdjoinRoot (Polynomial.X ^ b - Polynomial.C a) →ₐ[K] AdjoinRoot (Polynomial.X ^ b - Polynomial.C a) :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ b - Polynomial.C a) (Algebra.ofId K _) (algebraMap K _ g * AdjoinRoot.root _) (by
    have h : aeval (algebraMap K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) g * AdjoinRoot.root _) (Polynomial.X ^ b - Polynomial.C a)
        = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, root_pow_eq, ← map_pow, hg, map_one,
        one_mul, sub_self]
    exact h)

private theorem scaleRoot_root (g : K) (hg : g ^ b = 1) :
    scaleRoot a g hg (AdjoinRoot.root _) = algebraMap K _ g * AdjoinRoot.root _ := by
  simp [scaleRoot]

private theorem scaleRoot_pow (g : K) (hg : g ^ b = 1) (i : ℕ) :
    scaleRoot a g hg (AdjoinRoot.root _ ^ i) = algebraMap K _ (g ^ i) * AdjoinRoot.root _ ^ i := by
  rw [map_pow, scaleRoot_root, mul_pow, map_pow]

private theorem pow_pow_eq_one {ζ : K} (hζ : IsPrimitiveRoot ζ b) (k : ℕ) : (ζ ^ k) ^ b = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

private theorem sum_pow_mul {ζ : K} (hζ : IsPrimitiveRoot ζ b) (m : ℕ) :
    ∑ k ∈ Finset.range b, ζ ^ (k * m) = if b ∣ m then (b : K) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ∀ k ∈ Finset.range b, ζ ^ (k * (b * c)) = 1 := by
      intro k _
      rw [show k * (b * c) = b * (k * c) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    rw [Finset.sum_congr rfl this]; simp
  · have hne : ζ ^ m ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd m).mp h1)
    have : ∑ k ∈ Finset.range b, ζ ^ (k * m) = ∑ k ∈ Finset.range b, (ζ ^ m) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm]
    rw [this]
    have h2 := mul_geom_sum (ζ ^ m) b
    have h3 : (ζ ^ m) ^ b = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [h3, sub_self] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

private theorem not_dvd_aux {b : ℕ} (i j : Fin b) (h : i ≠ j) : ¬ b ∣ (b - (j : ℕ) + (i : ℕ)) := by
  rintro ⟨c, hc⟩
  have hi := i.2
  have hj := j.2
  have hij : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
  have hc2 : c < 2 := by
    by_contra hcc
    have : b * 2 ≤ b * c := Nat.mul_le_mul_left _ (not_lt.mp hcc)
    omega
  interval_cases c <;> omega

/-- The averaging identity `∑_k ζ^(-jk) σ_k(u) = b cⱼ ψʲ`. -/
private theorem average_eq {ζ : K} (hζ : IsPrimitiveRoot ζ b)
    (B : Module.Basis (Fin b) K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)))
    (hB : ⇑B = fun i : Fin b => AdjoinRoot.root (Polynomial.X ^ b - Polynomial.C a) ^ (i : ℕ))
    (u : AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) (j : Fin b) :
    ∑ k ∈ Finset.range b, (ζ ^ (k * (b - j))) • scaleRoot a (ζ ^ k) (pow_pow_eq_one hζ k) u =
      (b : K) • (B.repr u j • B j) := by
  have hσ : ∀ (k : ℕ) (i : Fin b), scaleRoot a (ζ ^ k) (pow_pow_eq_one hζ k) (B i) =
      (ζ ^ (k * i)) • B i := by
    intro k i
    rw [hB]
    simp only
    rw [scaleRoot_pow, ← Algebra.smul_def, pow_mul]
  conv_lhs => rw [← B.sum_repr u]
  simp only [map_sum, map_smul, Finset.smul_sum, hσ]
  rw [Finset.sum_comm]
  have step : ∀ i : Fin b, ∑ k ∈ Finset.range b,
      (ζ ^ (k * (b - (j : ℕ)))) • (B.repr u i • (ζ ^ (k * (i : ℕ))) • B i)
      = (B.repr u i * if b ∣ (b - (j : ℕ) + (i : ℕ)) then (b : K) else 0) • B i := by
    intro i
    rw [← sum_pow_mul hζ, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    rw [mul_add, pow_add]; ring
  simp only [step]
  rw [Finset.sum_eq_single j]
  · have : b ∣ (b - (j : ℕ) + (j : ℕ)) := by
      have := j.2; rw [Nat.sub_add_cancel this.le]
    rw [if_pos this, smul_smul, mul_comm]
  · intro i _ hij
    rw [if_neg (not_dvd_aux i j hij)]; simp
  · intro h; exact absurd (Finset.mem_univ j) h

/-- If `u ∈ K[t]/(t^b - a)` is integral over `F`, so is every component `cⱼ ψʲ` of `u` in the
basis of powers of `ψ`. -/
private theorem isIntegral_component {ζ : K} (hζ : IsPrimitiveRoot ζ b) (hb : (b : K) ≠ 0)
    (B : Module.Basis (Fin b) K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)))
    (hB : ⇑B = fun i : Fin b => AdjoinRoot.root (Polynomial.X ^ b - Polynomial.C a) ^ (i : ℕ))
    {u : AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)} (hu : _root_.IsIntegral F u) (j : Fin b) :
    _root_.IsIntegral F (B.repr u j • B j) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have hz : ∀ m : ℕ, _root_.IsIntegral F (algebraMap K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) (ζ ^ m)) := by
    intro m
    have : _root_.IsIntegral F (algebraMap K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) ζ) :=
      IsIntegral.of_pow hb0 (by rw [← map_pow, hζ.pow_eq_one, map_one]; exact isIntegral_one)
    rw [map_pow]; exact this.pow m
  have hinv : _root_.IsIntegral F (algebraMap K (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) (b : K)⁻¹) := by
    have : (b : K)⁻¹ = algebraMap F K ((b : F)⁻¹) := by
      rw [map_inv₀, map_natCast]
    rw [this, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  have key : B.repr u j • B j = (b : K)⁻¹ • ∑ k ∈ Finset.range b, (ζ ^ (k * (b - j))) •
        scaleRoot a (ζ ^ k) (pow_pow_eq_one hζ k) u := by
    rw [average_eq a hζ B hB u j, smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [key]
  have hsum : ∑ k ∈ Finset.range b, (ζ ^ (k * (b - j))) •
        scaleRoot a (ζ ^ k) (pow_pow_eq_one hζ k) u
        ∈ integralClosure F (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) := by
    refine Subalgebra.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact (hz _).mul (hu.map ((scaleRoot a (ζ ^ k) (pow_pow_eq_one hζ k)).restrictScalars F))
  rw [Algebra.smul_def]
  exact hinv.mul hsum

end Algebra

section Geometry

/-- A prime divisor is horizontal over an integral scheme `U` exactly when its generic point lies
over the generic point of `U`. -/
private theorem isHorizontal_iff_map_genericPoint' {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (P : MMP.Mori.PrimeDivisor X) :
    P.IsHorizontal π ↔ π P.genericPoint = _root_.genericPoint U := by
  have hs : (P.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  unfold MMP.Mori.PrimeDivisor.IsHorizontal
  rw [hs]
  constructor
  · intro h
    have h1 : Dense (closure {π P.genericPoint} : Set U) :=
      h.mono ((image_closure_subset_closure_image π.continuous).trans (by simp))
    have h2 : IsGenericPoint (π P.genericPoint) (Set.univ : Set U) := by
      simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
    exact ((genericPoint_spec U).eq h2).symm
  · intro h
    refine (dense_iff_closure_eq.mpr (genericPoint_spec U)).mono ?_
    rintro _ rfl
    exact ⟨P.genericPoint, subset_closure rfl, h⟩

/-- The pull-back of a nonzero rational function of `T` has order zero along every prime divisor
`Q` over the generic point of `T`. -/
private theorem ord_functionFieldMap_eq_zero_of_horizontal {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [IsIntegral T] (h : V ⟶ T) [IsDominant h]
    {Q : Mori.PrimeDivisor V}
    (hQ : h Q.genericPoint = _root_.genericPoint T) {t : T.functionField} (ht : t ≠ 0) :
    V.ord (functionFieldMap h t) Q.genericPoint = 0 := by
  have key : ∀ y : T, y = _root_.genericPoint T → ∀ c : T.functionField, c ≠ 0 →
      ∃ a : T.presheaf.stalk y, IsUnit a ∧
        algebraMap (T.presheaf.stalk y) T.functionField a = c := by
    rintro y rfl c hc
    refine ⟨c, (isUnit_iff_ne_zero (G₀ := T.functionField)).mpr hc, ?_⟩
    change (T.presheaf.stalkSpecializes _).hom c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, ha, hat⟩ := key _ hQ t ht
  have h1 := functionFieldMap_algebraMap_stalk h Q.genericPoint a
  rw [hat] at h1
  rw [h1]
  exact Q.ord_algebraMap_of_isUnit (ha.map _)

/-- If `c ^ b * a ^ i` is the pull-back of a rational function on `Y`, where `a` is the rational
function of `φ`, then `(i/b) div(φ) + div(c)` is vertical over `Y`. -/
private theorem isVertical_of_pow_mul_eq {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] {b : ℕ} (hb : 0 < b)
    (φ : (RationalFunctions X)ˣ) {c : X.functionField} (hc : c ≠ 0) (i : ℕ) (a' : Y.functionField)
    (h : c ^ b * (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) ^ i =
      functionFieldMap f a') :
    DivisorWithCoeffs.IsVertical f (((i : ℚ) / b) • Divisor.toQDivisor (principalDivisor φ) +
      Divisor.toQDivisor (principalDivisor
        (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom (Units.mk0 c hc)))) := by
  intro Q hQ hhor
  apply (Finsupp.mem_support_iff.mp hQ)
  have hgen := (isHorizontal_iff_map_genericPoint' f Q).1 hhor
  have ha : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  have hne : c ^ b * (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) ^ i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ha)
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hne h
  have h0 := ord_functionFieldMap_eq_zero_of_horizontal f hgen ha'
  rw [← h] at h0
  set a := rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) with hadef
  have e1 : X.ord (c ^ b * a ^ i) Q.genericPoint =
      b * X.ord c Q.genericPoint + i * X.ord a Q.genericPoint := by
    rw [Scheme.ord_mul (pow_ne_zero _ hc) (pow_ne_zero _ ha), ← zpow_natCast, ← zpow_natCast a,
      ord_zpow _ hc, ord_zpow _ ha]
  rw [e1] at h0
  have h0' : (b : ℚ) * (X.ord c Q.genericPoint : ℚ) + i * (X.ord a Q.genericPoint : ℚ) = 0 := by
    exact_mod_cast h0
  have hγ : rationalFunctionsEquivFunctionField X
      ((Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom (Units.mk0 c hc) :
        (RationalFunctions X)ˣ) : RationalFunctions X) = c := by simp
  rw [← DivisorWithCoeffs.coeff_apply]
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor,
    coeff_principalDivisor, smul_eq_mul]
  rw [PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField,
    PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField, hγ]
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  linarith

end Geometry

private theorem exists_algebraMap_eq_aux
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U)) {b : ℕ}
    {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : (b : X.functionField) ≠ 0)
    (hsplit : (Polynomial.X ^ b - 1 : Polynomial X.functionField).Splits)
    (a : X.functionField)
    (ha : a = rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) :
    letI := (functionFieldMap f).toAlgebra
    ∀ u : AdjoinRoot (Polynomial.X ^ b - Polynomial.C a),
      IsAlgebraic Y.functionField u →
        ∃ c : Y.functionField, algebraMap Y.functionField _ c = u := by
  letI := (functionFieldMap f).toAlgebra
  intro u hu
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits hb hsplit
  obtain ⟨B, hB⟩ := exists_basis_adjoinRoot_X_pow_sub_C hb0.ne' a
  have hint : _root_.IsIntegral Y.functionField u := hu.isIntegral
  have hcomp := fun j => isIntegral_component a hζ hb B hB hint j
  have hinj : Function.Injective (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a))) := by
    intro x y hxy
    have h0 : (⟨0, hb0⟩ : Fin b) = ⟨0, hb0⟩ := rfl
    have e : ∀ z : X.functionField, algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) z = z • B ⟨0, hb0⟩ := by
      intro z
      rw [hB]; simp [Algebra.smul_def]
    rw [e, e] at hxy
    have := congrArg (fun w => B.repr w ⟨0, hb0⟩) hxy
    simpa using this
  haveI : FaithfulSMul X.functionField
      (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hzero : ∀ j : Fin b, (j : ℕ) ≠ 0 → B.repr u j = 0 := by
    intro j hj
    by_contra hc
    have hxj := hcomp j
    have hpow : (B.repr u j • B j) ^ b =
        algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a))
          ((B.repr u j) ^ b * a ^ (j : ℕ)) := by
      rw [hB]
      simp only
      rw [Algebra.smul_def, mul_pow, ← pow_mul, mul_comm (j : ℕ) b, pow_mul, root_pow_eq,
        map_mul, map_pow, map_pow]
    have hy : _root_.IsIntegral Y.functionField ((B.repr u j) ^ b * a ^ (j : ℕ)) := by
      have := hxj.pow b
      rw [hpow] at this
      exact isIntegral_algebraMap_iff.mp this
    have hmem : (B.repr u j) ^ b * a ^ (j : ℕ) ∈ algebraicClosure Y.functionField X.functionField :=
      mem_algebraicClosure_iff.mpr hy.isAlgebraic
    rw [MMP.algebraicClosure_functionField_eq_bot_of_isIso_app f hf, IntermediateField.mem_bot]
      at hmem
    obtain ⟨a', ha'⟩ := hmem
    exact hφ j (Nat.pos_of_ne_zero hj) j.2
      (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        (Units.mk0 (B.repr u j) hc))
      (isVertical_of_pow_mul_eq f hb0 φ hc (j : ℕ) a' (by rw [← ha]; exact ha'.symm))
  have hu0 : u = algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - Polynomial.C a)) (B.repr u ⟨0, hb0⟩) := by
    conv_lhs => rw [← B.sum_repr u]
    rw [Finset.sum_eq_single (⟨0, hb0⟩ : Fin b)]
    · rw [hB]; simp [Algebra.smul_def]
    · intro j _ hj
      rw [hzero j (fun h => hj (Fin.ext h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc0 : _root_.IsIntegral Y.functionField (B.repr u ⟨0, hb0⟩) := by
    have := hcomp ⟨0, hb0⟩
    rw [hB] at this
    simp only [pow_zero, Algebra.smul_def, mul_one] at this
    exact isIntegral_algebraMap_iff.mp this
  have hmem : B.repr u ⟨0, hb0⟩ ∈ algebraicClosure Y.functionField X.functionField :=
    mem_algebraicClosure_iff.mpr hc0.isAlgebraic
  rw [MMP.algebraicClosure_functionField_eq_bot_of_isIso_app f hf, IntermediateField.mem_bot]
    at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  rw [hu0, ← hc, ← IsScalarTower.algebraMap_apply]

/-- **The base field is algebraically closed in the root field.** Let `f : X ⟶ Y` be a dominant
morphism of integral schemes with `X` normal and `𝒪_Y ⟶ f_* 𝒪_X` an isomorphism, let `(b, φ)` be
normalized for `f`, and suppose `k(X)` contains `b` distinct `b`-th roots of unity. Then every
element of `L = k(X)[t]/(t^b - φ)` that is algebraic over `k(Y)` (embedded by `f^*`) is the
image of an element of `k(Y)`. -/
@[mmp "lem_msp_root_cover_algebraically_closed"]
public theorem IsNormalizedData.exists_algebraMap_eq_of_isAlgebraic_adjoinRoot
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U)) {b : ℕ}
    {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : (b : X.functionField) ≠ 0)
    (hsplit : (Polynomial.X ^ b - 1 : Polynomial X.functionField).Splits) :
    letI := (functionFieldMap f).toAlgebra
    ∀ u : AdjoinRoot (Polynomial.X ^ b -
        Polynomial.C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X))),
      IsAlgebraic Y.functionField u →
        ∃ c : Y.functionField, algebraMap Y.functionField _ c = u :=
  exists_algebraMap_eq_aux hf hφ hb hsplit _ rfl

end MMP.Flips
