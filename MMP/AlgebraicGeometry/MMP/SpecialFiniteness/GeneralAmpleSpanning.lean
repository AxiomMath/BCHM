module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.RelativeN1FiniteDimensional
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalCurveNegativity

/-!
# General ample divisors spanning the relative Néron–Severi space

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial
normal variety `X`, `(f_j, Σ_j, G_j)` finitely many triples on `X` (`BCHM.LogResolutionTriple`:
a log resolution `f_j` of `(X, G_j)` with a reduced snc divisor `Σ_j`) and `A'` a `π`-ample
`ℚ`-divisor on `X`. Then there are a rational number `0 < δ ≤ 1/2` and a general family
`A_0, A_1, …, A_r` of ample `ℚ`-divisors over `U` with respect to these triples
(`BCHM.IsGeneralAmpleFamily`) such that `A_0 + δ (A_1 + ⋯ + A_r) ∼_{ℚ,U} A'` and every
`ℝ`-divisor on `X` is numerically equivalent over `U` to a real linear combination of
`A_1, …, A_r`.

The divisors `A_1, …, A_r` are general members `ℚ`-linearly equivalent over `U` to `π`-ample
Cartier divisors whose classes span the finite dimensional space `N¹(X/U)`, and `A_0` is a general
member of `A' - δ ∑ A_j` for `δ` small enough that this divisor is still `π`-ample.

## Main results

* `BCHM.exists_isGeneralAmpleFamily_spanning`: the existence of `δ` and of the general family
  `A_0, …, A_r`.

## Implementation notes

The family `A_0, …, A_r` is indexed by `Fin (r + 1)`, the spanning divisors being
`A_{j.succ}` for `j : Fin r`. The triples are indexed by an arbitrary finite type; a single triple
is the case of `Unit`. The base field `k` is an arbitrary algebraically closed field of
characteristic zero, and `π` is a morphism of `k`-schemes, `π ≫ s_U = s_X`. The divisor `A'` is an
arbitrary `ℚ`-divisor, which is `ℚ`-Cartier because `X` is `ℚ`-factorial. The schemes live in
`Scheme.{0}` and `k : Type`. Every `ℝ`-divisor on `X` being numerically equivalent over `U`
to a real combination of `A_1, …, A_r` is equivalent to `N¹(X/U)` being spanned by their classes,
and in particular forces `N¹(X/U)` to be finite dimensional.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Numerics

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

private theorem toRDivisor_eq_mapCoeffs_aux (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

private theorem exists_isRIntersectionNumber_aux (hX : Fourfold.IsQFactorial sX) (G : RDivisor X)
    (C : ProperCurve sX) : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber k sX G r L C x := by
  obtain ⟨m, r, L, hL, hG⟩ := hX.isCartierCombination (K := ℝ) G
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := k) (sX := sX) C (L j) (hL j)
  exact ⟨∑ j, r j * d j, m, r, L, hL, d, by simpa only [toRDivisor_eq_mapCoeffs_aux] using hG, hd,
    rfl⟩

/-- The intersection number `G · C` of an `ℝ`-divisor on a `ℚ`-factorial variety with a proper
curve. -/
private noncomputable def rInt (hX : Fourfold.IsQFactorial sX) (C : ProperCurve sX)
    (G : RDivisor X) : ℝ :=
  (exists_isRIntersectionNumber_aux hX G C).choose

private theorem rInt_eq (hX : Fourfold.IsQFactorial sX) {C : ProperCurve sX} {G : RDivisor X}
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (h : IsRIntersectionNumber k sX G r L C x) : rInt hX C G = x := by
  obtain ⟨m', r', L', h'⟩ := (exists_isRIntersectionNumber_aux hX G C).choose_spec
  exact (IsRIntersectionNumber.eq_and_linear k sX C).1 G r' L' r L _ _ h' h

private theorem isRIntersectionNumber_zero_aux (C : ProperCurve sX) :
    IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- The intersection number with a proper curve, as a linear form. -/
private noncomputable def rIntₗ (hX : Fourfold.IsQFactorial sX) (C : ProperCurve sX) :
    RDivisor X →ₗ[ℝ] ℝ where
  toFun := rInt hX C
  map_add' G₁ G₂ := by
    obtain ⟨m₁, r₁, L₁, h₁⟩ := (exists_isRIntersectionNumber_aux hX G₁ C).choose_spec
    obtain ⟨m₂, r₂, L₂, h₂⟩ := (exists_isRIntersectionNumber_aux hX G₂ C).choose_spec
    have h := (IsRIntersectionNumber.eq_and_linear k sX C).2 G₁ G₂ r₁ L₁ r₂ L₂ _ _ 1 1 h₁ h₂
    simp only [one_smul, one_mul] at h
    exact rInt_eq hX h
  map_smul' c G := by
    obtain ⟨m₁, r₁, L₁, h₁⟩ := (exists_isRIntersectionNumber_aux hX G C).choose_spec
    have h := (IsRIntersectionNumber.eq_and_linear k sX C).2 G 0 r₁ L₁ _ _ _ _ c 0 h₁
      (isRIntersectionNumber_zero_aux C)
    simp only [smul_zero, add_zero, mul_zero] at h
    rw [RingHom.id_apply, smul_eq_mul]
    exact rInt_eq hX h

private theorem rIntₗ_apply (hX : Fourfold.IsQFactorial sX) (C : ProperCurve sX) (G : RDivisor X) :
    rIntₗ hX C G = rInt hX C G :=
  rfl

/-- The intersection number of a Cartier divisor with a proper curve is its degree. -/
private theorem rInt_toRDivisor (hX : Fourfold.IsQFactorial sX) (C : ProperCurve sX)
    {w : Divisor X} (hw : w.IsCartier) :
    rInt hX C (Divisor.toRDivisor w) = (w.degreeOn k sX C.ι C.dim_le hw : ℝ) := by
  obtain ⟨d, hd⟩ := exists_isCartierIntersectionNumber (k := k) (sX := sX) C w hw
  rw [rInt_eq hX (m := 1) (r := fun _ => 1) (L := fun _ => w)
    ⟨fun _ => hw, fun _ => d, by simp, fun _ => hd, rfl⟩, hd.eq_degreeOn]
  simp

/-- The degree of a Cartier divisor on a proper curve is the degree of any Weil divisor with
isomorphic divisorial sheaf. -/
private theorem intersectionNumber_ofCartier_eq_degreeOn_aux [CompactSpace X]
    (A : X.CartierDivisor) {w : Divisor X} (hw : w.IsCartier)
    (e : MMP.CartierDivisor.sheaf A ≅ w.divisorialSheaf) (C : ProperCurve sX) :
    (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ A) =
      (w.degreeOn k sX C.ι C.dim_le hw : ℝ) := by
  haveI := hw.isInvertibleModule_divisorialSheaf
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast degreeOn_eq_of_iso k sX C.ι C.dim_le e

variable {U : Scheme.{0}}

/-- The intersection numbers with the proper curves contracted by `π`, as a linear map on
`ℝ`-divisors. -/
private noncomputable def degreeMap (hX : Fourfold.IsQFactorial sX) (π : X ⟶ U) :
    RDivisor X →ₗ[ℝ] ({C : ProperCurve sX // C.IsContractedBy π} → ℝ) :=
  LinearMap.pi fun C => rIntₗ hX C.1

private theorem degreeMap_apply (hX : Fourfold.IsQFactorial sX) (π : X ⟶ U) (D : RDivisor X)
    (C : {C : ProperCurve sX // C.IsContractedBy π}) :
    degreeMap hX π D C = rInt hX C.1 D :=
  rfl

/-- On a `ℚ`-factorial variety, numerical equivalence over `U` is equality of the intersection
numbers with the contracted curves. -/
private theorem isWeil_iff (hX : Fourfold.IsQFactorial sX) (π : X ⟶ U) {D E : RDivisor X} :
    IsWeilNumericallyEquivalentOver k sX π D E ↔ degreeMap hX π D = degreeMap hX π E := by
  constructor
  · rintro ⟨-, -, h⟩
    funext C
    obtain ⟨x, m, r, L, hx⟩ := exists_isRIntersectionNumber_aux hX (D - E) C.1
    have hx0 : x = 0 :=
      h C.1 C.2 m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero_aux C.1)
    have h1 : rIntₗ hX C.1 (D - E) = 0 := by rw [rIntₗ_apply, rInt_eq hX hx, hx0]
    rwa [map_sub, sub_eq_zero] at h1
  · intro hDE
    refine ⟨hX.isCartierCombination _, hX.isCartierCombination _,
      fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
    rw [← rInt_eq hX h₁, ← rInt_eq hX h₂]
    have h0 : rIntₗ hX C D = rIntₗ hX C E := congrFun hDE ⟨C, hC⟩
    have h1 : rIntₗ hX C (D - E) = 0 := by rw [map_sub, h0, sub_self]
    have h2 : rInt hX C (0 : RDivisor X) = 0 := by
      rw [← rIntₗ_apply, map_zero]
    rw [h2, ← rIntₗ_apply, h1]

private theorem degreeMap_toRDivisor_mem_range [CompactSpace X] [IsIntegral X]
    (hX : Fourfold.IsQFactorial sX) (π : X ⟶ U) {L : Divisor X} (hL : L.IsCartier) :
    degreeMap hX π (Divisor.toRDivisor L) ∈
      LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π) := by
  obtain ⟨E, hE⟩ : ∃ E : X.CartierDivisor, MMP.Intersection.IsWeilDivisorOfCartier E L :=
    MMP.Mori.Divisor.IsCartier.exists_isWeilDivisorOfCartier hL
  refine ⟨KCartierDivisor.ofCartier ℝ E, ?_⟩
  funext C
  rw [MMP.Fourfold.relativeDegreeMap_apply, degreeMap_apply, rInt_toRDivisor hX C.1 hL]
  have := intersectionNumber_ofCartier_eq_degreeOn_aux E hL
    hE.nonempty_sheaf_iso_divisorialSheaf.some C.1
  simpa [OneCycle.intersectionNumber] using this

/-- A set whose span is finite dimensional contains finitely many vectors with the same span. -/
theorem exists_fin_family_span_eq {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (G : Set V) [FiniteDimensional K (Submodule.span K G)] :
    ∃ (n : ℕ) (g : Fin n → V), (∀ i, g i ∈ G) ∧
      Submodule.span K (Set.range g) = Submodule.span K G := by
  have hFG : (Submodule.span K G).FG := (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  obtain ⟨t, htG, hSt⟩ := (Submodule.fg_span_iff_fg_span_finset_subset G).1 hFG
  refine ⟨t.card, fun i => (t.equivFin.symm i : V), fun i => htG (t.equivFin.symm i).2, ?_⟩
  have : Set.range (fun i => (t.equivFin.symm i : V)) = (t : Set V) := by
    ext x
    refine ⟨?_, fun hx => ⟨t.equivFin ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (t.equivFin.symm i).2
  rw [this, hSt]

/-- Numerical equivalence over `U` to a linear combination is unchanged by replacing the
terms with numerically equivalent ones. -/
private theorem isWeil_sum_smul_aux (hX : Fourfold.IsQFactorial sX) (π : X ⟶ U) {p : ℕ}
    (c : Fin p → ℝ) {D : RDivisor X} (F G : Fin p → RDivisor X)
    (hFG : ∀ j, IsWeilNumericallyEquivalentOver k sX π (F j) (G j))
    (hc : IsWeilNumericallyEquivalentOver k sX π D (∑ j, c j • G j)) :
    IsWeilNumericallyEquivalentOver k sX π D (∑ j, c j • F j) := by
  rw [isWeil_iff hX π] at hc ⊢
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, (isWeil_iff hX π).1 (hFG j)]

/-- Finitely many `π`-ample Cartier divisors span `N¹(X/U)`. -/
private theorem exists_isRelativelyAmpleCartier_span [IsAlgClosed k] [CharZero k] [CompactSpace X]
    [IsIntegral X] {sU : U ⟶ Spec (.of k)} [CompactSpace U]
    [AlgebraicGeometry.IsQuasiProjectiveVariety k sX]
    [AlgebraicGeometry.IsQuasiProjectiveVariety k sU]
    (hX : Fourfold.IsQFactorial sX) {π : X ⟶ U} (hπ : IsProjective π) (hπU : π ≫ sU = sX)
    {H₀ : Divisor X} (hH₀ : IsRelativelyAmpleCartier π H₀) :
    ∃ (p : ℕ) (H : Fin p → Divisor X), (∀ i, IsRelativelyAmpleCartier π (H i)) ∧
      ∀ D : RDivisor X, ∃ c : Fin p → ℝ,
        IsWeilNumericallyEquivalentOver k sX π D (∑ i, c i • Divisor.toRDivisor (H i)) := by
  classical
  haveI : IsProper π := hπ.isProper
  haveI : QuasiCompact π := inferInstance
  obtain ⟨hfin, -⟩ :=
    MMP.Fourfold.RelativeNumericalDivisorClasses.finiteDimensional_and_span_ofCartier_eq_top
      sX sU π hπ hπU
  let Φ := degreeMap hX π
  let G : Set ({C : ProperCurve sX // C.IsContractedBy π} → ℝ) :=
    {g | ∃ H : Divisor X, IsRelativelyAmpleCartier π H ∧ Φ (Divisor.toRDivisor H) = g}
  let S := Submodule.span ℝ G
  have hmemS : ∀ {L : Divisor X}, L.IsCartier → Φ (Divisor.toRDivisor L) ∈ S := by
    intro L hL
    obtain ⟨m, hm⟩ :=
      (MMP.Flips.Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add
        π hH₀ hL).exists
    have key : Φ (Divisor.toRDivisor L) = Φ (Divisor.toRDivisor (m • H₀ + L)) -
        (m : ℝ) • Φ (Divisor.toRDivisor H₀) := by
      have : Divisor.toRDivisor (m • H₀ + L) =
          (m : ℝ) • Divisor.toRDivisor H₀ + Divisor.toRDivisor L := by
        ext P
        simp [Divisor.coeff_toRDivisor]
      rw [this, map_add, map_smul]
      abel
    rw [key]
    exact S.sub_mem (Submodule.subset_span ⟨_, hm, rfl⟩)
      (S.smul_mem _ (Submodule.subset_span ⟨H₀, hH₀, rfl⟩))
  have hDS : ∀ D : RDivisor X, Φ D ∈ S := by
    intro D
    obtain ⟨m, r, L, hL, hD⟩ := hX.isCartierCombination (K := ℝ) D
    have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
      simpa only [toRDivisor_eq_mapCoeffs_aux] using hD
    rw [hD', map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact S.smul_mem _ (hmemS (hL j))
  have hSle : S ≤ LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨H, hH, rfl⟩
    exact degreeMap_toRDivisor_mem_range hX π hH.1
  haveI : FiniteDimensional ℝ (LinearMap.range (MMP.Fourfold.relativeDegreeMap sX π)) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange _)
  haveI : FiniteDimensional ℝ (Submodule.span ℝ G) := Submodule.finiteDimensional_of_le hSle
  obtain ⟨n, g, hgG, hgS⟩ := exists_fin_family_span_eq (K := ℝ) G
  choose H hHa hHv using hgG
  refine ⟨n, H, hHa, fun D => ?_⟩
  have hDt : Φ D ∈ Submodule.span ℝ (Set.range g) := by
    rw [hgS]
    exact hDS D
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hDt
  refine ⟨c, (isWeil_iff hX π).2 ?_⟩
  have hHv' : ∀ i, degreeMap hX π (Divisor.toRDivisor (H i)) = g i := hHv
  rw [map_sum]
  simp only [map_smul, hHv']
  exact hc.symm

end Numerics

section QLinear

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {π : X ⟶ U}

private theorem qLinearlyEquivalentOver_of_sub {D D' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π (D - D') 0) :
    RDivisor.QLinearlyEquivalentOver π D D' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by simpa only [sub_zero] using h⟩

private theorem qLinearlyEquivalentOver_sub_zero {D D' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π D D') :
    RDivisor.QLinearlyEquivalentOver π (D - D') 0 := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by simpa only [sub_zero] using h⟩

private theorem qLinearlyEquivalentOver_zero :
    RDivisor.QLinearlyEquivalentOver π (0 : RDivisor X) 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem qLinearlyEquivalentOver_add {E E' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π E 0) (h' : RDivisor.QLinearlyEquivalentOver π E' 0) :
    RDivisor.QLinearlyEquivalentOver π (E + E') 0 := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  obtain ⟨k', l', r', φ', s', L', hL', h'⟩ := h'
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => Fin.addCases (motive := fun j => (Fin.append L L' j).IsCartier ∧
      ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty ((Fin.append L L' j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩))
      (fun i => by simpa only [Fin.append_left] using hL i)
      (fun i => by simpa only [Fin.append_right] using hL' i) j, ?_⟩
  rw [sub_zero] at h h' ⊢
  rw [h, h', Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  abel

private theorem qLinearlyEquivalentOver_smul {E : RDivisor X} (q : ℚ)
    (h : RDivisor.QLinearlyEquivalentOver π E 0) :
    RDivisor.QLinearlyEquivalentOver π ((q : ℝ) • E) 0 := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => q * r i, φ, fun j => q * s j, L, hL, ?_⟩
  rw [sub_zero] at h ⊢
  rw [h, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> rw [mul_smul]

private theorem qLinearlyEquivalentOver_sum {ι : Type*} (s : Finset ι) (f : ι → RDivisor X)
    (h : ∀ i ∈ s, RDivisor.QLinearlyEquivalentOver π (f i) 0) :
    RDivisor.QLinearlyEquivalentOver π (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qLinearlyEquivalentOver_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact qLinearlyEquivalentOver_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem toRDivisor_qsmul_aux (q : ℚ) (D : QDivisor X) :
    (q • D).toRDivisor = (q : ℝ) • D.toRDivisor := by
  ext P
  change (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
  simp

private theorem qLinearlyEquivalentOver_add_smul_sum_aux {p : ℕ} (A A₀ : Fin (p + 1) → QDivisor X)
    (A' : QDivisor X) (δ : ℚ)
    (hA'eq : A'.toRDivisor = (A₀ 0).toRDivisor + (δ : ℝ) • ∑ j : Fin p, (A₀ j.succ).toRDivisor)
    (hlin : ∀ j, RDivisor.QLinearlyEquivalentOver π (A j).toRDivisor (A₀ j).toRDivisor) :
    RDivisor.QLinearlyEquivalentOver π (A 0 + δ • ∑ j : Fin p, A j.succ).toRDivisor
      A'.toRDivisor := by
  apply qLinearlyEquivalentOver_of_sub
  have e : (A 0 + δ • ∑ j : Fin p, A j.succ).toRDivisor - A'.toRDivisor =
      ((A 0).toRDivisor - (A₀ 0).toRDivisor) +
        (δ : ℝ) • ∑ j : Fin p, ((A j.succ).toRDivisor - (A₀ j.succ).toRDivisor) := by
    rw [map_add, toRDivisor_qsmul_aux, map_sum, hA'eq, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [e]
  exact qLinearlyEquivalentOver_add (qLinearlyEquivalentOver_sub_zero (hlin 0))
    (qLinearlyEquivalentOver_smul δ (qLinearlyEquivalentOver_sum _ _ fun j _ =>
      qLinearlyEquivalentOver_sub_zero (hlin j.succ)))

end QLinear

private theorem exists_rat_pos_le_half_lt_aux {δ₀ : ℝ} (h : 0 < δ₀) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 / 2 ∧ (δ : ℝ) < δ₀ := by
  obtain ⟨δ, hδ0, hδlt⟩ := exists_rat_btwn (lt_min h (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨δ, by exact_mod_cast hδ0, ?_, hδlt.trans_le (min_le_left _ _)⟩
  have h2 : (δ : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
    push_cast
    exact (hδlt.trans_le (min_le_right _ _)).le
  exact_mod_cast h2

/-- **General ample divisors spanning `N¹(X/U)`.** Let `U` be a normal projective variety,
`π : X ⟶ U` a projective morphism of `k`-schemes from a `ℚ`-factorial normal variety `X`,
`T j = (f_j, Σ_j, G_j)` finitely many triples on `X` and `A'` a `π`-ample `ℚ`-divisor on `X`.
Then there are a rational number `0 < δ ≤ 1/2` and a general family `A_0, …, A_r` of ample
`ℚ`-divisors over `U` with respect to the triples such that `A_0 + δ ∑_{j ≥ 1} A_j ∼_{ℚ,U} A'` and
every `ℝ`-divisor on `X` is numerically equivalent over `U` to a real linear combination of
`A_1, …, A_r`. -/
@[mmp "lem_bsl_spanning_primes"]
public theorem exists_isGeneralAmpleFamily_spanning
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsNormal U]
    (hU : Mori.IsProjectiveVariety k sU) {π : X ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπU : π ≫ sU = sX) (hX : Fourfold.IsQFactorial sX)
    {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {A' : QDivisor X} (hA' : IsRelativelyAmple π A'.toRDivisor) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (r : ℕ) (A : Fin (r + 1) → QDivisor X),
      IsGeneralAmpleFamily sX π T A ∧
      RDivisor.QLinearlyEquivalentOver π (A 0 + δ • ∑ j : Fin r, A j.succ).toRDivisor
        A'.toRDivisor ∧
      ∀ D : RDivisor X, ∃ t : Fin r → ℝ,
        IsWeilNumericallyEquivalentOver k sX π D (∑ j, t j • (A j.succ).toRDivisor) := by
  classical
  have hXn : Mori.IsNormalVariety k sX := hX.1
  haveI : IsIntegral X := hXn.1.toIsIntegral
  have hXp : Mori.IsProjectiveVariety k sX := Mori.IsProjectiveVariety.of_isProjective hU hπ hπU
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  haveI : IsIntegral U := hU.toIsIntegral
  haveI : QuasiCompact sU := hU.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety k sX :=
    @AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k _ _ sX hXp
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety k sU :=
    @AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k _ _ sU hU
  haveI : IsProper π := hπ.isProper
  have hUn : Mori.IsNormalVariety k sU := ⟨hU.toIsVariety, inferInstance⟩
  obtain ⟨m, r, L, hm, -, hL, -⟩ := id hA'
  obtain ⟨p, H, hHa, hHspan⟩ :=
    exists_isRelativelyAmpleCartier_span (sU := sU) hX hπ hπU (hL ⟨0, hm⟩)
  obtain ⟨δ₀, hδ₀, hpert⟩ := exists_pos_isRelativelyAmple_add_sum_smul k sX sU hXn hUn π hπU hA'
    (fun i : Fin p => -Divisor.toRDivisor (H i)) (fun i => hX.isCartierCombination _)
  obtain ⟨δ, hδq, hδhalf, hδlt⟩ := exists_rat_pos_le_half_lt_aux hδ₀
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδq
  have hamp := hpert (fun _ => (δ : ℝ)) fun _ => (abs_of_pos hδ0).trans_lt hδlt
  let A₀ : Fin (p + 1) → QDivisor X :=
    Fin.cons (A' - δ • ∑ i, Divisor.toQDivisor (H i)) (fun i => Divisor.toQDivisor (H i))
  have hA₀zero : (A₀ 0).toRDivisor =
      A'.toRDivisor - (δ : ℝ) • ∑ i, Divisor.toRDivisor (H i) := by
    simp only [A₀, Fin.cons_zero, map_sub, toRDivisor_qsmul_aux, map_sum, QDivisor.toRDivisor_toQDivisor]
  have hA₀succ : ∀ i, (A₀ i.succ).toRDivisor = Divisor.toRDivisor (H i) := fun i => by
    simp only [A₀, Fin.cons_succ, QDivisor.toRDivisor_toQDivisor]
  have hA₀q : ∀ i, (A₀ i).IsQCartier := fun i => Fourfold.isQCartier_of_isQFactorial sX hX _
  have hA₀a : ∀ i, IsRelativelyAmple π (A₀ i).toRDivisor := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hA₀zero]
      have : A'.toRDivisor - (δ : ℝ) • ∑ i, Divisor.toRDivisor (H i) =
          A'.toRDivisor + ∑ i, (δ : ℝ) • -Divisor.toRDivisor (H i) := by
        simp [Finset.smul_sum, sub_eq_add_neg]
      rw [this]
      exact hamp
    · rw [hA₀succ]
      exact ⟨1, fun _ => 1, fun _ => H j, le_rfl, fun _ => one_pos, fun _ => hHa j, by simp⟩
  obtain ⟨A, hA, hlin⟩ :=
    exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hXp hU hπU T A₀ hA₀q hA₀a
  have hA'eq : A'.toRDivisor =
      (A₀ 0).toRDivisor + (δ : ℝ) • ∑ j : Fin p, (A₀ j.succ).toRDivisor := by
    rw [hA₀zero]
    simp only [hA₀succ]
    abel
  refine ⟨δ, hδq, hδhalf, p, A, hA, qLinearlyEquivalentOver_add_smul_sum_aux A A₀ A' δ hA'eq hlin,
    fun D => ?_⟩
  obtain ⟨c, hc⟩ := hHspan D
  refine ⟨c, isWeil_sum_smul_aux hX π c (fun j => (A j.succ).toRDivisor)
    (fun j => Divisor.toRDivisor (H j)) (fun j => ?_) hc⟩
  have h1 := hlin j.succ
  rw [hA₀succ] at h1
  obtain ⟨k₁, l, r, φ, s, L, hL, h⟩ := h1
  exact RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k) (sX := sX)
    ⟨k₁, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, h⟩

end MMP.BCHM

end
