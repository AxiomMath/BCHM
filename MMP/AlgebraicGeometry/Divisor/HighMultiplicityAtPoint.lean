module

public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
public import MMP.AlgebraicGeometry.MMP.Threefold.SurfaceLocalRings
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion

/-!
# A divisor of high multiplicity at a point

Let `X` be a smooth variety of dimension `n` over an algebraically closed field `k`, `x ∈ X` a
closed point, `L` a divisor on `X` and `j ≥ 0` an integer with
`h⁰(X, 𝒪_X(L)) > binom(j + n, n)`. Then some effective divisor `M ∼ L` has `mult_x M ≥ j + 1`.

The local ring `R = 𝒪_{X,x}` is regular of dimension `n` with residue field `k`, so
`dim_k R ⧸ 𝔪^{j+1} = binom(j + n, n)`. If `g` is a local equation of `L` at `x`, the `k`-linear
map `H⁰(X, 𝒪_X(L)) → R ⧸ 𝔪^{j+1}`, `s ↦ s g`, has a nonzero kernel element `s`, and
`M = div(s) + L` is effective, linearly equivalent to `L`, with local equation `s g ∈ 𝔪^{j+1}`
at `x`; hence `mult_x M ≥ j + 1`.

## Main results

* `Divisor.exists_nonneg_linearlyEquivalent_le_multiplicityAt`: if
  `h⁰(X, 𝒪_X(L)) > binom(j + n, n)`, some effective divisor `M ∼ L` has `mult_x M ≥ j + 1`.

## Implementation notes

In [BCHM], `k = ℂ`, `X` is projective and `L` is Cartier. Over an arbitrary algebraically closed
field `k` the residue field at the closed point `x` is still `k`. Smoothness of `X` makes every
divisor on `X` Cartier. Projectivity is not needed: `h⁰(X, 𝒪_X(L))` is a `Module.finrank`, so the
inequality `h⁰(X, 𝒪_X(L)) > binom(j + n, n)` forces `H⁰(X, 𝒪_X(L))` to be finite-dimensional. For
`n = 0`, `R` is a field and `R ⧸ 𝔪^{j+1} = R` has dimension `1 = binom(j, 0)`. The multiplicity
`mult_x M = ∑ mᵢ mult_x Pᵢ` is `DivisorWithCoeffs.multiplicityAt`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

open MMP.Mori

/-! ### Local algebra -/

open IsLocalRing in
/-- `dim_k R ⧸ 𝔪^{ℓ+1} = dim_k R ⧸ 𝔪^ℓ + dim_k 𝔪^ℓ ⧸ 𝔪^{ℓ+1}`, as ranks. -/
private theorem rank_quotient_pow_succ {k : Type*} [Field k] {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] (ℓ : ℕ) :
    Module.rank k (R ⧸ maximalIdeal R ^ (ℓ + 1)) = Module.rank k (R ⧸ maximalIdeal R ^ ℓ) +
      Module.rank k (↥(maximalIdeal R ^ ℓ) ⧸
        (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ ℓ))) := by
  set m := maximalIdeal R
  have hJI : m ^ (ℓ + 1) ≤ m ^ ℓ := Ideal.pow_le_pow_right (Nat.le_succ ℓ)
  let π : (R ⧸ m ^ (ℓ + 1)) →ₗ[k] (R ⧸ m ^ ℓ) := (Ideal.Quotient.factorₐ k hJI).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hJI
  let ι : ↥(m ^ ℓ) →ₗ[R] R ⧸ m ^ (ℓ + 1) := (Submodule.mkQ (m ^ (ℓ + 1))) ∘ₗ (m ^ ℓ).subtype
  have hmap : Submodule.map (m ^ ℓ).subtype (m • ⊤ : Submodule R ↥(m ^ ℓ)) = m ^ (ℓ + 1) := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul, pow_succ']
  have hker : LinearMap.ker ι = (m • ⊤ : Submodule R ↥(m ^ ℓ)) := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, ι, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← hmap, Submodule.mem_map]
    refine ⟨fun ⟨z, hz, hzy⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    rwa [← (Subtype.ext hzy : z = ⟨y, hy⟩)]
  have hrange : (ι.restrictScalars k).range = LinearMap.ker π := by
    ext z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [LinearMap.mem_range, LinearMap.mem_ker, π, AlgHom.toLinearMap_apply,
      Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨⟨y, hy⟩, hyr⟩
      have h1 : Ideal.Quotient.mk (m ^ (ℓ + 1)) y = Ideal.Quotient.mk (m ^ (ℓ + 1)) r := hyr
      rw [Ideal.Quotient.eq] at h1
      simpa using (m ^ ℓ).sub_mem hy (hJI h1)
    · intro h
      exact ⟨⟨r, h⟩, rfl⟩
  have e1 := LinearMap.rank_range_add_rank_ker π
  rw [LinearMap.range_eq_top.2 hπ, rank_top, ← hrange] at e1
  have e2 : Module.rank k ↥(ι.restrictScalars k).range =
      Module.rank k (↥(m ^ ℓ) ⧸ (m • ⊤ : Submodule R ↥(m ^ ℓ))) := by
    rw [← ((ι.restrictScalars k).quotKerEquivRange).rank_eq]
    have hk : LinearMap.ker (ι.restrictScalars k) =
        (m • ⊤ : Submodule R ↥(m ^ ℓ)).restrictScalars k := by
      rw [← hker]; rfl
    rw [hk]
    exact (Submodule.Quotient.restrictScalarsEquiv k _).rank_eq
  rw [← e1, e2]

open IsLocalRing in
/-- In a regular local `k`-algebra `R` of dimension `n ≥ 1` with residue field finite over `k`,
`R ⧸ 𝔪^ℓ` is finite-dimensional over `k`, of dimension `[R ⧸ 𝔪 : k] · binom(ℓ + n - 1, n)`. -/
private theorem finrank_quotient_pow_eq {k : Type*} [Field k] {R : Type*} [CommRing R]
    [IsRegularLocalRing R] [Algebra k R] {n : ℕ} (hn : 1 ≤ n) (hdim : ringKrullDim R = n)
    (hκ : Module.Finite k (R ⧸ maximalIdeal R)) (ℓ : ℕ) :
    Module.Finite k (R ⧸ maximalIdeal R ^ ℓ) ∧
      Module.finrank k (R ⧸ maximalIdeal R ^ ℓ) =
        Module.finrank k (R ⧸ maximalIdeal R) * (ℓ + n - 1).choose n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set m := maximalIdeal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  induction ℓ with
  | zero =>
    have : Subsingleton (R ⧸ m ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; infer_instance
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | succ ℓ ih =>
    obtain ⟨hfin, hrk⟩ := ih
    have hg := MMP.Foundation.finrank_pow_maximalIdeal_quotient_smul_top (R := R) hn hdim ℓ
    set Q := ↥(m ^ ℓ) ⧸ (m • ⊤ : Submodule R ↥(m ^ ℓ))
    have hQpos : 0 < Module.finrank (R ⧸ m) Q := by
      rw [hg]; exact Nat.choose_pos (by omega)
    have hQfin : Module.Finite (R ⧸ m) Q := Module.finite_of_finrank_pos hQpos
    have hQk : Module.Finite k Q := Module.Finite.trans (R ⧸ m) Q
    have hQrk : Module.finrank k Q = Module.finrank k (R ⧸ m) * (ℓ + n').choose n' := by
      rw [← Module.finrank_mul_finrank k (R ⧸ m) Q, hg,
        show ℓ + (n' + 1) - 1 = ℓ + n' by omega, show n' + 1 - 1 = n' by omega]
    have hrank := rank_quotient_pow_succ (k := k) (R := R) ℓ
    rw [← Module.finrank_eq_rank k (R ⧸ m ^ ℓ), ← Module.finrank_eq_rank k Q,
      ← Nat.cast_add] at hrank
    have hfin' : Module.Finite k (R ⧸ m ^ (ℓ + 1)) :=
      Module.rank_lt_aleph0_iff.mp (by rw [hrank]; exact Cardinal.natCast_lt_aleph0)
    refine ⟨hfin', ?_⟩
    rw [← Module.finrank_eq_rank k (R ⧸ m ^ (ℓ + 1))] at hrank
    rw [Nat.cast_injective hrank, hrk, hQrk, ← mul_add]
    congr 1
    rw [show ℓ + 1 + (n' + 1) - 1 = (ℓ + n') + 1 by omega, Nat.choose_succ_succ',
      show ℓ + (n' + 1) - 1 = ℓ + n' by omega]
    ring

open IsLocalRing in
/-- In a regular local `k`-algebra `R` of dimension `n`, with residue field finite over `k`,
`R ⧸ 𝔪^{j+1}` is finite-dimensional over `k`, of dimension `[R ⧸ 𝔪 : k] · binom(j + n, n)`.
For `n = 0` the ring is a field. -/
private theorem finrank_quotient_pow_succ_eq {k : Type*} [Field k] {R : Type*} [CommRing R]
    [IsRegularLocalRing R] [Algebra k R] {n : ℕ} (hdim : ringKrullDim R = n)
    (hκ : Module.Finite k (R ⧸ maximalIdeal R)) (j : ℕ) :
    Module.Finite k (R ⧸ maximalIdeal R ^ (j + 1)) ∧
      Module.finrank k (R ⧸ maximalIdeal R ^ (j + 1)) =
        Module.finrank k (R ⧸ maximalIdeal R) * (j + n).choose n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsp := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at hsp
    have hm : maximalIdeal R = ⊥ := by
      have h0 : Submodule.spanFinrank (maximalIdeal R) = 0 := by exact_mod_cast hsp
      exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).1 h0
    have hpow : maximalIdeal R ^ (j + 1) = maximalIdeal R := by
      rw [hm]; simp
    rw [hpow]
    exact ⟨hκ, by simp⟩
  · have := finrank_quotient_pow_eq hn hdim hκ (j + 1)
    rwa [show j + 1 + n - 1 = j + n by omega] at this

/-- A finite field extension of an algebraically closed field has degree one. -/
private theorem finrank_eq_one_of_isAlgClosed {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [Module.Finite k K] : Module.finrank k K = 1 := by
  have := Algebra.IsAlgebraic.of_finite k K
  have h : Function.Surjective (algebraMap k K) := IsSepClosed.algebraMap_surjective k K
  have hb : Function.Bijective (algebraMap k K) := ⟨(algebraMap k K).injective, h⟩
  rw [(AlgEquiv.ofBijective (Algebra.ofId k K) hb).toLinearEquiv.symm.finrank_eq,
    Module.finrank_self]

open IsLocalRing in
/-- The residue field of a local `k`-algebra, finite over an algebraically closed field `k`, has
degree one over `k`. -/
private theorem finrank_residueField_eq_one {k R : Type*} [Field k] [IsAlgClosed k] [CommRing R]
    [IsLocalRing R] [Algebra k R] (hκ : Module.Finite k (R ⧸ maximalIdeal R)) :
    Module.finrank k (R ⧸ maximalIdeal R) = 1 := by
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  haveI := hκ
  exact finrank_eq_one_of_isAlgClosed (k := k) (K := R ⧸ maximalIdeal R)

/-! ### Orders in a regular local ring -/

section Order

open IsLocalRing

/-- A nonzero element of `𝔪^ℓ` has order at least `ℓ`. -/
private theorem le_maximalIdealOrder {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {φ : S} (hφ : φ ≠ 0) {ℓ : ℕ} (h : φ ∈ maximalIdeal S ^ ℓ) :
    ℓ ≤ MMP.Flips.maximalIdealOrder S φ := by
  by_contra hlt
  exact (MMP.Flips.maximalIdealOrder_spec hφ).2 (Ideal.pow_le_pow_right (not_le.mp hlt) h)

/-- A unit has order zero. -/
private theorem maximalIdealOrder_of_isUnit {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {u : S} (hu : IsUnit u) : MMP.Flips.maximalIdealOrder S u = 0 := by
  by_contra hne
  have h := (MMP.Flips.maximalIdealOrder_spec hu.ne_zero).1
  exact (mem_maximalIdeal _).1 (Ideal.pow_le_self hne h) hu

/-- The order of `∏ fᵢ^{aᵢ}` in a regular local ring is `∑ aᵢ ord(fᵢ)`. -/
private theorem maximalIdealOrder_prod_pow {S : Type*} [CommRing S] [IsRegularLocalRing S]
    {ι : Type*} (s : Finset ι) (f : ι → S) (a : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    MMP.Flips.maximalIdealOrder S (∏ i ∈ s, f i ^ a i) =
      ∑ i ∈ s, a i * MMP.Flips.maximalIdealOrder S (f i) := by
  classical
  haveI := IsRegularLocalRing.isDomain S
  have hpow : ∀ g : S, g ≠ 0 → ∀ n : ℕ,
      MMP.Flips.maximalIdealOrder S (g ^ n) = n * MMP.Flips.maximalIdealOrder S g := by
    intro g hg n
    induction n with
    | zero => simpa using maximalIdealOrder_of_isUnit (S := S) isUnit_one
    | succ n ih =>
      rw [pow_succ, MMP.Flips.maximalIdealOrder_mul (pow_ne_zero _ hg) hg, ih]; ring
  induction s using Finset.induction_on with
  | empty => simpa using maximalIdealOrder_of_isUnit (S := S) isUnit_one
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      MMP.Flips.maximalIdealOrder_mul (pow_ne_zero _ hfi)
        (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hfs j hj)),
      hpow _ hfi, ih hfs]

/-- Associated elements of a regular local ring have the same order. -/
private theorem maximalIdealOrder_eq_of_associated {S : Type*} [CommRing S]
    [IsRegularLocalRing S] {a b : S} (ha : a ≠ 0) (h : Associated a b) :
    MMP.Flips.maximalIdealOrder S a = MMP.Flips.maximalIdealOrder S b := by
  obtain ⟨u, rfl⟩ := h
  rw [MMP.Flips.maximalIdealOrder_mul ha u.isUnit.ne_zero, maximalIdealOrder_of_isUnit u.isUnit,
    add_zero]

end Order

/-! ### Local equations of effective divisors on a smooth variety -/

section LocalEquation

open Opposite

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X]

/-- Near any point `q`, a prime divisor `P` of a smooth variety has a local equation which is a
regular function `f` on an open `W ∋ q`, whose germ at `q` generates the ideal of `P`. -/
private theorem exists_localEquation_single (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX]
    (P : MMP.Mori.PrimeDivisor X) (q : X) :
    ∃ (W : X.Opens) (hq : q ∈ W) (f : Γ(X, W)) (φ : (RationalFunctions X)ˣ),
      Divisor.IsLocalEquation (Finsupp.single P 1 : Divisor X) W φ ∧
      (∀ (Z : irreducibleComponents X) (hZ : componentGenericPoint X Z ∈ W),
        (φ : RationalFunctions X) Z = (X.presheaf.germ W _ hZ).hom f) ∧
      IdealSheafData.stalk P.idealSheaf q = Ideal.span {(X.presheaf.germ W q hq).hom f} := by
  have hd := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  obtain ⟨U, hqU, g, φ, hφ, hloc, hideal⟩ := hd.2.1 P q
  refine ⟨U, hqU, g, φ, hloc, hφ, ?_⟩
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ P.idealSheaf q U hqU, hideal,
    Ideal.map_span, Set.image_singleton]

private theorem ord_prod {s : Finset (MMP.Mori.PrimeDivisor X)} (E : MMP.Mori.PrimeDivisor X)
    (φ : MMP.Mori.PrimeDivisor X → (RationalFunctions X)ˣ) :
    E.ord (∏ P ∈ s, φ P) = ∑ P ∈ s, E.ord (φ P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ord_mul, ih]

/-- Near any point `q`, an effective divisor `D` on a smooth variety has a local equation `φ`
which is a regular function `f` on an open `W ∋ q`, whose germ at `q` generates
`I_{D,q} = ∏_E I_{E,q}^{d_E}`. -/
private theorem exists_localEquation_span_eq_localIdeal (sX : X ⟶ Spec (.of k))
    [IsSmoothVariety k sX] (D : Divisor X) (hD : 0 ≤ D) (q : X) :
    ∃ (W : X.Opens) (hq : q ∈ W) (f : Γ(X, W)) (φ : (RationalFunctions X)ˣ),
      D.IsLocalEquation W φ ∧
      (∀ (Z : irreducibleComponents X) (hZ : componentGenericPoint X Z ∈ W),
        (φ : RationalFunctions X) Z = (X.presheaf.germ W _ hZ).hom f) ∧
      Ideal.span {(X.presheaf.germ W q hq).hom f} = localIdeal q D := by
  classical
  choose W' hq' f' φ' hloc' hφ' hst' using fun P => exists_localEquation_single sX P q
  set V : X.Opens := D.support.inf W' with hV
  have hqV : q ∈ V := by
    rw [← SetLike.mem_coe, hV, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simp only [Function.comp_apply, Set.iInf_eq_iInter, Set.mem_iInter, SetLike.mem_coe]
    exact fun P _ => hq' P
  have hle : ∀ P ∈ D.support, V ≤ W' P := fun P hP => Finset.inf_le (f := W') hP
  let n : MMP.Mori.PrimeDivisor X → ℕ := fun P => (D P).toNat
  let g : D.support → Γ(X, V) := fun P => X.presheaf.map (homOfLE (hle P.1 P.2)).op (f' P.1)
  have hgerm : ∀ (P : D.support) (y : X) (hy : y ∈ V),
      (X.presheaf.germ V y hy).hom (g P) =
        (X.presheaf.germ (W' P.1) y (hle P.1 P.2 hy)).hom (f' P.1) :=
    fun P y hy => X.presheaf.germ_res_apply _ _ _ _
  refine ⟨V, hqV, ∏ P ∈ D.support.attach, g P ^ n P, ∏ P ∈ D.support, φ' P ^ n P,
    ?_, ?_, ?_⟩
  · rintro E ⟨y, hyE, hyV⟩
    rw [ord_prod]
    simp only [PrimeDivisor.ord_pow]
    have hE : ∀ P ∈ D.support, E.ord (φ' P) = if P = E then 1 else 0 := by
      intro P hP
      rw [← hloc' P E ⟨y, hyE, hle P hP hyV⟩]
      by_cases h : P = E
      · subst h; simp [DivisorWithCoeffs.coeff_single_self]
      · rw [if_neg h, DivisorWithCoeffs.coeff_single_of_ne h]
    rw [Finset.sum_congr rfl fun P hP => by rw [hE P hP]]
    simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    rw [DivisorWithCoeffs.coeff_apply]
    split_ifs with h
    · exact (Int.toNat_of_nonneg (hD E)).symm
    · exact Finsupp.notMem_support_iff.1 h
  · intro Z hZ
    rw [Units.coe_prod, Finset.prod_apply, map_prod, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [Units.val_pow_eq_pow_val, Pi.pow_apply, map_pow, hgerm, hφ']
  · rw [map_prod, ← Ideal.prod_span_singleton, localIdeal,
      ← Finset.prod_attach D.support (fun E => IdealSheafData.stalk E.idealSheaf q ^ (D E).toNat)]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [map_pow, ← Ideal.span_singleton_pow, hgerm, hst']

end LocalEquation

/-! ### Sections vanishing to high order at a point -/

section Sections

open IsLocalRing Opposite

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X]

/-- The local expression `ψ σ` at `x` of a global section `σ` of `𝒪_X(N)`, for a local equation
`ψ` of `N` on a neighbourhood of `x`, is the image of an element of `𝒪_{X,x}`. -/
private theorem exists_stalk_eq_mul (N : Divisor X) {U : X.Opens} {x : X} (hxU : x ∈ U)
    {ψ : (RationalFunctions X)ˣ} (hψ : N.IsLocalEquation U ψ) {Z : irreducibleComponents X}
    (hxZ : x ∈ Z.1) (σ : N.divisorialSubmodule ⊤) :
    ∃ r : X.presheaf.stalk x, (stalkToRationalFunctions X hxZ).hom r =
      (ψ : RationalFunctions X) Z * σ.1 ⟨Z, trivial⟩ := by
  let φU : ToType ((rationalFunctionsPresheaf X).obj (op U)) :=
    fun Z' => (ψ : RationalFunctions X) Z'.1 * σ.1 ⟨Z'.1, trivial⟩
  have h0 : (0 : Divisor X).IsDivisorialSection U φU := by
    intro E hE
    have hψE : E.OrdGE (E.ord ψ) ((ψ : RationalFunctions X) E.component) :=
      Or.inr (E.valuation_component ψ).ge
    have hσE := σ.2 E (by obtain ⟨y, hy, -⟩ := hE; exact ⟨y, hy, trivial⟩)
    refine (hψE.mul hσE).mono (le_of_eq ?_)
    rw [DivisorWithCoeffs.coeff_zero, hψ E hE]; ring
  exact h0.exists_stalk_eq hxU hxZ

/-- The evaluation in the function field of a rational function whose `Z`-component comes from
`𝒪_{X,x}` is the image of that element. -/
private theorem evalFF_eq_algebraMap {x : X} {Z : irreducibleComponents X} (hxZ : x ∈ Z.1)
    (w : RationalFunctions X) (t : X.presheaf.stalk x)
    (h : w Z = (stalkToRationalFunctions X hxZ).hom t) :
    MMP.Threefold.Mori.Helpers.evalFF Z w = algebraMap (X.presheaf.stalk x) X.functionField t := by
  change (X.presheaf.stalkSpecializes _).hom (w Z) = _
  rw [h, stalkToRationalFunctions]
  change (X.presheaf.stalkSpecializes _ ≫ X.presheaf.stalkSpecializes _).hom t =
    (X.presheaf.stalkSpecializes _).hom t
  rw [TopCat.Presheaf.stalkSpecializes_comp]

/-- On an integral scheme every prime divisor lies on the unique irreducible component. -/
private theorem component_eq (E : MMP.Mori.PrimeDivisor X) (Z : irreducibleComponents X) :
    E.component = Z := by
  have h := irreducibleComponents_eq_singleton (X := X)
  have h1 : (E.component : Set X) ∈ ({Set.univ} : Set (Set X)) := h ▸ E.component.2
  have h2 : (Z : Set X) ∈ ({Set.univ} : Set (Set X)) := h ▸ Z.2
  exact Subtype.ext ((Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm)

/-- If `h⁰(X, N) > dim_k 𝒪_{X,x} / 𝔪_x^ℓ`, some nonzero global section of `𝒪_X(N)` has local
expression at `x` a nonzero element of `𝔪_x^ℓ`. -/
private theorem exists_ne_zero_localExpression_mem_pow (sX : X ⟶ Spec (.of k)) {x : X}
    (N : Divisor X) {U : X.Opens} (hxU : x ∈ U) {ψ : (RationalFunctions X)ˣ}
    (hψ : N.IsLocalEquation U ψ) {Z : irreducibleComponents X} (hxZ : x ∈ Z.1) (ℓ : ℕ)
    (hfin : letI := stalkAlgebra sX x
      FiniteDimensional k (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ ℓ))
    (hlt : letI := stalkAlgebra sX x
      letI := Module.compHom (N.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
      Module.finrank k (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ ℓ) <
        Module.finrank k (N.divisorialSubmodule ⊤)) :
    ∃ (σ : N.divisorialSubmodule ⊤) (hσ0 : σ ≠ 0) (s : X.presheaf.stalk x),
      (stalkToRationalFunctions X hxZ).hom s = (ψ : RationalFunctions X) Z * σ.1 ⟨Z, trivial⟩ ∧
      s ≠ 0 ∧ s ∈ maximalIdeal (X.presheaf.stalk x) ^ ℓ := by
  letI := stalkAlgebra sX x
  letI := Module.compHom (N.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
  have hj : Function.Injective (stalkToRationalFunctions X hxZ).hom :=
    stalkToRationalFunctions_injective hxZ
  choose r hr using exists_stalk_eq_mul N hxU hψ hxZ
  have hgerm : ∀ g : Γ(X, ⊤), (stalkToRationalFunctions X hxZ).hom
      ((X.presheaf.germ ⊤ x trivial).hom g) =
        (X.presheaf.germ ⊤ (componentGenericPoint X Z) trivial).hom g :=
    fun g => TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf
      (show x ∈ (⊤ : X.Opens) from trivial) _ g
  let T : N.divisorialSubmodule ⊤ →ₗ[k] X.presheaf.stalk x ⧸ maximalIdeal _ ^ ℓ :=
    { toFun := fun σ => Ideal.Quotient.mk _ (r σ)
      map_add' := fun σ τ => by
        rw [← map_add]
        congr 1
        apply hj
        rw [map_add, hr, hr, hr]
        exact mul_add _ _ _
      map_smul' := fun c σ => by
        change _ = Ideal.Quotient.mk _ (c • r σ)
        congr 1
        apply hj
        rw [Algebra.smul_def, map_mul, hr, hr]
        change (ψ : RationalFunctions X) Z *
            ((scalarsToGlobalSections k sX c) • σ.1) ⟨Z, trivial⟩ =
          (stalkToRationalFunctions X hxZ).hom
            ((X.presheaf.germ ⊤ x trivial).hom (scalarsToGlobalSections k sX c)) *
            ((ψ : RationalFunctions X) Z * σ.1 ⟨Z, trivial⟩)
        rw [rationalFunctions_smul_apply, hgerm]
        exact mul_left_comm _ _ _ }
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
    omega
  obtain ⟨σ, hσmem, hσ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨σ, hσ0, r σ, hr σ, fun h0 => ?_, Ideal.Quotient.eq_zero_iff_mem.1 hσmem⟩
  have h1 := hr σ
  rw [h0, map_zero] at h1
  have hψu : IsUnit ((ψ : RationalFunctions X) Z) := (Pi.isUnit_iff.mp ψ.isUnit) Z
  have hφu : IsUnit (σ.1 ⟨Z, trivial⟩) :=
    (Pi.isUnit_iff.mp (Divisor.isUnit_sectionToRationalFunctions hσ0).unit.isUnit) Z
  exact (hψu.mul hφu).ne_zero h1.symm

/-- On a smooth variety, if a nonzero `s ∈ 𝔪_x^ℓ` is a unit multiple of a local generator of the
ideal of an effective divisor `M'` at `x`, then `mult_x M' ≥ ℓ`. -/
private theorem le_multiplicityAt_of_isUnit_mul_mem_pow (sX : X ⟶ Spec (.of k))
    [IsSmoothVariety k sX] (hsm : IsSmoothScheme sX) {x : X} {M' : Divisor X} (heff : 0 ≤ M')
    {W : X.Opens} (hxW : x ∈ W) {f : Γ(X, W)}
    (hspan : Ideal.span {(X.presheaf.germ W x hxW).hom f} = localIdeal x M')
    {a s : X.presheaf.stalk x} (ha : IsUnit a) (haf : a * (X.presheaf.germ W x hxW).hom f = s)
    (hs0 : s ≠ 0) {ℓ : ℕ} (hs : s ∈ maximalIdeal (X.presheaf.stalk x) ^ ℓ) :
    (ℓ : ℤ) ≤ M'.multiplicityAt x := by
  haveI := MMP.Resolution.Aux.smooth_of_isSmoothScheme' sX hsm
  haveI : IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_over_field sX x
  haveI := IsRegularLocalRing.isDomain (X.presheaf.stalk x)
  have hf0 : (X.presheaf.germ W x hxW).hom f ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at haf
    exact hs0 haf.symm
  have hpi : ∀ E : MMP.Mori.PrimeDivisor X, MMP.Mori.SurfaceAux.piOf sX hsm x E ≠ 0 := by
    intro E
    by_cases h : x ∈ E.support
    · exact (MMP.Mori.SurfaceAux.prime_piOf h).ne_zero
    · rw [MMP.Mori.SurfaceAux.piOf_of_notMem h]
      exact one_ne_zero
  have hass := Ideal.span_singleton_eq_span_singleton.1 (hspan.trans
    (MMP.Mori.SurfaceAux.localIdeal_eq_span (sY := sX) (hsm := hsm) (q := x) M'))
  have hmult := MMP.Mori.SurfaceAux.divisor_multiplicityAt_eq (sY := sX) (hsm := hsm) (q := x)
    (fun E => MMP.Flips.maximalIdealOrder _ (MMP.Mori.SurfaceAux.piOf sX hsm x E))
    (fun E => MMP.Flips.maximalIdealOrder_spec (hpi E)) M'
    (DivisorWithCoeffs.isEffective_iff_nonneg.2 heff)
  rw [hmult]
  have hℓ := le_maximalIdealOrder hs0 hs
  rw [← haf, MMP.Flips.maximalIdealOrder_mul ha.ne_zero hf0, maximalIdealOrder_of_isUnit ha,
    zero_add, maximalIdealOrder_eq_of_associated hf0 hass,
    maximalIdealOrder_prod_pow _ _ _ fun E _ => hpi E] at hℓ
  exact_mod_cast hℓ

/-- **A section vanishing to high order.** On a smooth variety `X`, let `N` be a Cartier divisor
and `x ∈ X` a point. If `h⁰(X, N) > dim_k 𝒪_{X,x} / 𝔪_x^ℓ`, then some effective `M' ∼ N` has
`mult_x M' ≥ ℓ`. -/
private theorem exists_le_multiplicityAt_of_finrank_lt (sX : X ⟶ Spec (.of k))
    [IsSmoothVariety k sX] (hsm : IsSmoothScheme sX) {x : X} (N : Divisor X) (hN : N.IsCartier)
    (ℓ : ℕ)
    (hfin : letI := stalkAlgebra sX x
      FiniteDimensional k (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ ℓ))
    (hlt : letI := stalkAlgebra sX x
      letI := Module.compHom (N.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
      Module.finrank k (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ ℓ) <
        Module.finrank k (N.divisorialSubmodule ⊤)) :
    ∃ M' : Divisor X, M'.IsEffective ∧ M'.LinearlyEquivalent N ∧
      (ℓ : ℤ) ≤ M'.multiplicityAt x := by
  obtain ⟨U, hxU, ψ, hψ⟩ := hN x
  obtain ⟨Z, hxZ⟩ := exists_mem_irreducibleComponents x
  obtain ⟨σ, hσ0, s, hs, hs0, hsℓ⟩ :=
    exists_ne_zero_localExpression_mem_pow sX N hxU hψ hxZ ℓ hfin hlt
  have heff : 0 ≤ N.zeroDivisor σ hσ0 := Divisor.zeroDivisor_nonneg N σ hσ0
  refine ⟨N.zeroDivisor σ hσ0, DivisorWithCoeffs.isEffective_iff_nonneg.2 heff,
    ⟨(Divisor.isUnit_sectionToRationalFunctions hσ0).unit, by
      rw [Divisor.zeroDivisor_eq, add_sub_cancel_right]⟩, ?_⟩
  set M' := N.zeroDivisor σ hσ0 with hM'
  set φ := (Divisor.isUnit_sectionToRationalFunctions hσ0).unit
  have hM'U : M'.IsLocalEquation U (ψ * φ) := by
    intro E hE
    rw [hM', Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
      hψ E hE, PrimeDivisor.ord_mul]
    ring
  obtain ⟨W, hxW, f, φ', hloc, hφ', hspan⟩ :=
    exists_localEquation_span_eq_localIdeal sX M' heff x
  have hu : ∀ E : MMP.Mori.PrimeDivisor X, x ∈ E.support → E.ord (ψ * φ * φ'⁻¹) = 0 := by
    intro E hxE
    rw [PrimeDivisor.ord_mul, PrimeDivisor.ord_inv, ← hM'U E ⟨x, hxE, hxU⟩,
      ← hloc E ⟨x, hxE, hxW⟩]
    ring
  set ev := MMP.Threefold.Mori.Helpers.evalFF Z
  have hne : ev ((ψ * φ * φ'⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) ≠ 0 :=
    ((ψ * φ * φ'⁻¹).isUnit.map ev).ne_zero
  obtain ⟨a, ha, hau⟩ := MMP.Mori.exists_isUnit_algebraMap_stalk_eq_of_forall_ord_eq_zero x hne
    fun E hxE => by
      have := MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord E (ψ * φ * φ'⁻¹)
      rw [component_eq E Z] at this
      rw [← this]
      exact hu E hxE
  have hr' : algebraMap (X.presheaf.stalk x) X.functionField s =
      ev ((ψ * φ : (RationalFunctions X)ˣ) : RationalFunctions X) :=
    (evalFF_eq_algebraMap hxZ _ _ (by rw [hs]; rfl)).symm
  have hf' : algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.germ W x hxW).hom f) =
      ev (φ' : RationalFunctions X) := by
    refine (evalFF_eq_algebraMap hxZ _ _ ?_).symm
    rw [hφ' Z ((genericPoint_mem_iff Z W).mpr ⟨x, hxW, hxZ⟩), stalkToRationalFunctions,
      TopCat.Presheaf.germ_stalkSpecializes_apply]
  have haf : a * (X.presheaf.germ W x hxW).hom f = s := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [map_mul, hau, hf', hr', ← map_mul]
    congr 1
    simp
  exact le_multiplicityAt_of_isUnit_mul_mem_pow sX hsm heff hxW hspan ha haf hs0 hsℓ

end Sections

/-- **A divisor of high multiplicity at a point.** Let `X` be a smooth variety of dimension `n`
over an algebraically closed field `k`, `x` a closed point, `L` a divisor and `j` a natural number
with `h⁰(X, 𝒪_X(L)) > binom(j + n, n)`. Then there is an effective divisor `M ∼ L` with
`mult_x M ≥ j + 1`. -/
@[mmp "lem_bfd_high_multiplicity_divisor"]
public theorem exists_nonneg_linearlyEquivalent_le_multiplicityAt {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ}
    (hn : topologicalKrullDim X = n) {x : X} (hx : IsClosed ({x} : Set X)) (L : Divisor X)
    (j : ℕ) (hL : (j + n).choose n < h0 k sX L) :
    ∃ M : Divisor X, 0 ≤ M ∧ M.LinearlyEquivalent L ∧ (j + 1 : ℤ) ≤ M.multiplicityAt x := by
  have hsm : IsSmoothScheme sX := (isSmoothScheme_iff sX).2 inferInstance
  have hcart : L.IsCartier := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 L
  letI := stalkAlgebra sX x
  haveI : IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_over_field sX x
  have hdimx : ringKrullDim (X.presheaf.stalk x) = n := by
    rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X sX x hx,
      ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X sX x, hn]
  have hκ : Module.Finite k (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :=
    finite_residueField_over_field_of_isClosed k sX x hx
  obtain ⟨hfin, hrk⟩ := finrank_quotient_pow_succ_eq hdimx hκ j
  have hκ1 : Module.finrank k
      (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) = 1 :=
    finrank_residueField_eq_one hκ
  rw [hκ1, one_mul] at hrk
  obtain ⟨M, hM, hlin, hmult⟩ := exists_le_multiplicityAt_of_finrank_lt sX hsm L hcart (j + 1)
    hfin (by
      show Module.finrank k _ < _
      rw [hrk]; exact hL)
  exact ⟨M, DivisorWithCoeffs.isEffective_iff_nonneg.1 hM, hlin, by exact_mod_cast hmult⟩

end MMP.Mori.Divisor
