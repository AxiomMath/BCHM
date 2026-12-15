module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Singularities.Snc.ComponentLocalEquation
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toroidal.SncBase

/-!
# Existence of base charts

Let `(B, D_B)` be an SNC base over a perfect field `k` (`IsSNCBase`) and `b ∈ B`, and let
`D_1, …, D_r` be the irreducible components of `D_B` passing through `b`. Then there is a base
chart `(V, u_1, …, u_r)` of `(B, D_B)` at `b` (`IsBaseChart`) whose functions are indexed by these
components, with `V(u_i) = D_i ∩ V` as sets for every `i`.

The proof first works at a closed point `p` of `closure {b}`. Local equations `u_1, …, u_s` of
the components of `D_B` through `p` are part of a regular system of parameters of `𝒪_{B,p}`, so
their differentials are linearly independent in `Ω_{B/k} ⊗ k(p)`. A morphism of smooth
`k`-schemes whose differential is injective on cotangent spaces at `p` is smooth near `p`, so
`(u_1, …, u_s)` is smooth near `p`. One then discards the components that do not pass through
`b`.

## Main results

* `exists_isBaseChart`: every point of an SNC base has a base chart whose functions cut out the
  components of the boundary through that point.

## Implementation notes

* The irreducible components of the reduced divisor `D_B` are the prime divisors `E` with nonzero
  coefficient, `E ∈ D.support`; those through `b` are the ones with `b ∈ E.support`. The number
  `r` of them and the numbering `D_1, …, D_r` are recorded together as an equivalence `e` from
  `Fin r` onto this set of prime divisors.
* The zero locus `V(u_i) ⊆ V` is `B.zeroLocus {u i} ∩ V`; Mathlib's `Scheme.zeroLocus` of a set of
  sections over `V` also contains the complement of `V`.
* Abramovich–Karu [AK00] work over `ℂ`. The statement is made over any perfect field: the
  argument uses that the residue field `k(p)` of a closed point is separable over `k`, so that
  `𝔪_p/𝔪_p² → Ω_{B/k} ⊗ k(p)` is an isomorphism. Some such hypothesis is needed: over
  `k = 𝔽_ℓ(t)` the divisor `{y = 0} + {y = x^ℓ - t}` on `𝔸²_k` has smooth components meeting
  along a regular system of parameters at the point `(x^ℓ - t, y)`, but the differentials of the
  local equations agree there, so no base chart with `r = 2` exists at that point.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- The image of a regular system of parameters under a ring isomorphism of local rings is a
regular system of parameters. -/
private theorem isRegularSystemOfParameters_map_ringEquiv' {A A' : Type*} [CommRing A]
    [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (e : A ≃+* A') {n : ℕ} {z : Fin n → A}
    (hz : Mori.IsRegularSystemOfParameters z) :
    Mori.IsRegularSystemOfParameters (fun i => e (z i)) := by
  refine ⟨?_, ?_⟩
  · have h1 : Ideal.span (Set.range fun i => e (z i)) = (Ideal.span (Set.range z)).map e := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [h1, hz.1]
    exact map_ringEquiv_maximalIdeal e
  · rw [← ringKrullDim_eq_of_ringEquiv e]; exact hz.2

/-- At a closed point of a smooth scheme over a perfect field, the differentials of a regular
system of parameters are a basis of `Ω_{𝒪_{X,x}/k}`: the linear-combination map is bijective. -/
private theorem bijective_linearCombination_D_of_perfectField' {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Smooth sX] (x : X)
    (hx : IsClosed ({x} : Set X)) {n : ℕ} {z : Fin n → X.presheaf.stalk x}
    (hz : Mori.IsRegularSystemOfParameters z) :
    letI := Mori.stalkAlgebra sX x
    Function.Bijective (Finsupp.linearCombination (X.presheaf.stalk x)
      (fun i => KaehlerDifferential.D k (X.presheaf.stalk x) (z i))) := by
  let := Mori.stalkAlgebra sX x
  obtain ⟨_, _, _⟩ := MMP.Flips.ResolutionInputs.stalk_facts sX x
  have := MMP.Flips.ResolutionInputs.finite_residueField_of_isClosed sX x hx
  have : Algebra.IsAlgebraic k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.IsAlgebraic.of_finite k _
  have : Algebra.IsSeparable k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  have : Module.Projective (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] :=
    ((Algebra.formallySmooth_iff _ _).mp ‹_›).1
  have : Module.Flat (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] := .of_projective
  obtain ⟨hz0, hli, -⟩ := MMP.Flips.ResolutionInputs.cotangent_basis_of_regular z hz.1 hz.2
  apply Module.IsLocalRing.linearCombination_bijective_of_flat
  refine ⟨MMP.Flips.ResolutionInputs.linearIndependent_tmul_D k z hz0 hli, ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  exact top_le_iff.mp (MMP.Flips.ResolutionInputs.span_tmul_D k z hz.1)

/-- **Regular parameters at a closed point give a smooth map to affine space.** Let `X` be smooth
over a perfect field `k`, `x` a closed point, `t` a regular system of parameters of `𝒪_{X,x}`, and
`g` finitely many global functions whose germs at `x` are distinct members of `t`. Then `g` is a
smooth morphism to affine space on a neighbourhood of `x`. -/
private theorem exists_smooth_homOfVector_of_isRegularSystemOfParameters' {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Smooth sX] (x : X)
    (hx : IsClosed ({x} : Set X)) {n : ℕ} {t : Fin n → X.presheaf.stalk x}
    (ht : Mori.IsRegularSystemOfParameters t) {σ : Type u} [Finite σ] (g : σ → Γ(X, ⊤))
    (j : σ → Fin n) (hj : Function.Injective j)
    (hg : ∀ s, (X.presheaf.germ ⊤ x trivial).hom (g s) = t (j s)) :
    ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ AffineSpace.homOfVector sX g) := by
  refine MMP.exists_mem_smooth_homOfVector_of_linearIndependent sX g x ?_
  let A := X.presheaf.stalk x
  let R₀ := (Spec (.of k)).presheaf.stalk (sX x)
  letI algR₀A : Algebra R₀ A := (sX.stalkMap x).hom.toAlgebra
  letI algkA : Algebra k A := Mori.stalkAlgebra sX x
  letI algkR₀ : Algebra k R₀ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial).hom.toAlgebra
  haveI : IsScalarTower k R₀ A := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    have h := Scheme.Hom.germ_stalkMap sX ⊤ x trivial
    have key : ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫ X.presheaf.germ ⊤ x trivial) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial) ≫
          sX.stalkMap x := by
      rw [Category.assoc, h]; rfl
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) c
  have hk : Function.Bijective (algebraMap k R₀) := by
    change Function.Bijective
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial).hom)
    constructor
    · exact RingHom.injective _
    · intro a
      obtain ⟨U, hyU, s, rfl⟩ :=
        TopCat.Presheaf.germ_exist (Spec (.of k)).presheaf (x := sX x) a
      have hU : U = ⊤ := by
        refine top_unique fun z _ => ?_
        have : z = sX x := Subsingleton.elim _ _
        subst this; exact hyU
      subst hU
      obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 s
      exact ⟨c, by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact congrArg _ hc⟩
  have hbij := bijective_linearCombination_D_of_perfectField' sX x hx ht
  let B := MMP.Flips.ResolutionInputs.basisOfBijective _ hbij
  have hli : LinearIndependent (ResidueField A)
      (fun s => (1 : ResidueField A) ⊗ₜ[A] D k A (t (j s))) := by
    have := (B.baseChange (ResidueField A)).linearIndependent.comp j hj
    convert this using 1
    funext s
    rw [Function.comp_apply, Module.Basis.baseChange_apply,
      MMP.Flips.ResolutionInputs.basisOfBijective_apply]
  have := Helpers_lem_tsr_snc_chart_exists.linearIndependent_tmul_D_of_bijective
    (R₀ := R₀) hk (fun s => t (j s)) hli
  simp only [hg]
  exact this

/-- **Regular parameters at a closed point give a smooth map on an open subscheme.** Let `B` be
smooth over a perfect field `k`, `W` an open subscheme, `x ∈ W` a closed point of `B`, `t` a
regular system of parameters of `𝒪_{B,x}`, and `s` finitely many sections over `W` whose germs at
`x` are distinct members of `t`. Then the coordinates `s` are smooth on a neighbourhood of `x` in
`W`. -/
private theorem exists_smooth_homOfVector_open' {k : Type u} [Field k] [PerfectField k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) [Smooth sB] (W : B.Opens) (x : W)
    (hx : IsClosed ({x.1} : Set B)) {n : ℕ} {t : Fin n → B.presheaf.stalk x.1}
    (ht : Mori.IsRegularSystemOfParameters t) {σ : Type u} [Finite σ] (s : σ → Γ(B, W))
    (j : σ → Fin n) (hj : Function.Injective j)
    (hs : ∀ a, (B.presheaf.germ W x.1 x.2).hom (s a) = t (j a)) :
    ∃ U : W.toScheme.Opens, (x : W.toScheme) ∈ U ∧
      Smooth (U.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a))) := by
  have : Smooth (W.ι ≫ sB) := inferInstance
  let x' : W.toScheme := x
  have hx' : IsClosed ({x'} : Set W.toScheme) := by
    have := hx.preimage W.ι.continuous
    convert this using 1
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  let e : (B.presheaf.stalk x.1) ≃+* (W.toScheme.presheaf.stalk x') :=
    (W.stalkIso x).symm.commRingCatIsoToRingEquiv
  have hrsop := isRegularSystemOfParameters_map_ringEquiv' e ht
  refine exists_smooth_homOfVector_of_isRegularSystemOfParameters' (W.ι ≫ sB) x' hx' hrsop
    (fun a => W.topIso.inv.hom (s a)) j hj fun a => ?_
  rw [Helpers_lem_tsr_snc_chart_exists.germ_topIso_inv, hs]
  rfl

/-- The morphism `X ⟶ Spec k[σ]` given by sections `v` is, up to the canonical isomorphism of
`Spec k[σ]` with affine space, the morphism `AffineSpace.homOfVector`. -/
private theorem toSpecΓ_comp_eval₂_comp_specIso_inv {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {σ : Type u} (v : σ → Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v))) ≫ (AffineSpace.SpecIso σ (.of k)).inv
      = AffineSpace.homOfVector f v := by
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (MvPolynomial.C : (CommRingCat.of k) →+* MvPolynomial σ k) ≫
        CommRingCat.ofHom (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) =
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
      ext a; simp
    rw [this, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro i
    set φ : CommRingCat.of (MvPolynomial σ k) ⟶ Γ(X, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) with hφ
    have h := congrArg (fun g => g.hom (MvPolynomial.X i : MvPolynomial σ k))
      (Scheme.ΓSpecIso_inv_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.toSpecΓ_appTop]
    erw [← h]
    simp [hφ]

/-- Smoothness of the morphism `X ⟶ Spec k[σ]` given by sections `v` follows from smoothness of
the corresponding morphism to affine space. -/
private theorem smooth_toSpecΓ_comp_eval₂ {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {σ : Type u} (v : σ → Γ(X, ⊤))
    (h : Smooth (AffineSpace.homOfVector f v)) :
    Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v))) := by
  have e := toSpecΓ_comp_eval₂_comp_specIso_inv f v
  have : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v)) =
      AffineSpace.homOfVector f v ≫ (AffineSpace.SpecIso σ (.of k)).hom := by
    rw [← e]; simp
  rw [this]
  infer_instance

private theorem closure_range_singleFinsupp (r : ℕ) :
    AddSubmonoid.closure (Set.range fun i : ULift.{u} (Fin r) =>
      (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ)) = ⊤ := by
  refine top_unique fun f _ => ?_
  have : f = f.sum fun i n => n • (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    refine Finsupp.sum_congr fun i _ => ?_
    simp [Finsupp.smul_single]
  rw [this]
  exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
    (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

/-- The monomial `x₁ ⋯ x_r` of `k[ℕ^r]`, a generator of the ideal of the toric boundary. -/
private noncomputable def toricMonomial (k : Type u) [Field k] (r : ℕ) :
    AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ) :=
  AddMonoidAlgebra.of' k (ULift.{u} (Fin r) →₀ ℕ)
    (∑ i : ULift.{u} (Fin r), (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ))

private theorem coe_support_monoidToricBoundary {k : Type u} [Field k] (r : ℕ) :
    (((monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).support :
      TopologicalSpace.Closeds (Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) :
      Set (Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) =
      (PrimeSpectrum.zeroLocus ({toricMonomial k r} : Set (AddMonoidAlgebra k _)) :
        Set (Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) := by
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ))
    (closure_range_singleFinsupp r)
  have hz : ((PrimeSpectrum.basicOpen (toricMonomial k r) :
      Set (PrimeSpectrum (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))))ᶜ =
      PrimeSpectrum.zeroLocus {toricMonomial k r} := by
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  have hcl := (PrimeSpectrum.isClosed_zeroLocus ({toricMonomial k r} :
    Set (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).closure_eq
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  show closure ((Set.range _)ᶜ) = _
  rw [hrange]
  exact (congrArg closure hz).trans hcl

private theorem toricMonomial_eq_prod_X {k : Type u} [Field k] (r : ℕ) :
    (toricMonomial k r : MvPolynomial (ULift.{u} (Fin r)) k) =
      ∏ i : ULift.{u} (Fin r), MvPolynomial.X i := by
  have := Helpers_lem_tsr_res2_chart_boundary_ideal.prod_single_aux' (k := k)
    (Finset.univ : Finset (ULift.{u} (Fin r)))
    (fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ))
  exact this.symm

private theorem preimage_support_monoidToricBoundary {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {r : ℕ} (v : ULift.{u} (Fin r) → Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(X, ⊤))).base ⁻¹'
      ((monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).support : Set _) =
      X.zeroLocus {∏ i, v i} := by
  set φ : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(X, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) with hφ
  have hm : φ.hom (toricMonomial k r) = ∏ i, v i := by
    rw [hφ]
    show MvPolynomial.eval₂Hom _ v (toricMonomial k r : MvPolynomial _ k) = _
    rw [toricMonomial_eq_prod_X, map_prod]
    simp
  have h1 : (X.toSpecΓ ≫ Spec.map φ).base ⁻¹'
      ((monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).support : Set _) =
      X.toSpecΓ.base ⁻¹' PrimeSpectrum.zeroLocus {φ.hom (toricMonomial k r)} := by
    ext y
    show (Spec.map φ).base (X.toSpecΓ.base y) ∈
        (((monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).support :
          TopologicalSpace.Closeds (Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) :
          Set (Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) ↔
      X.toSpecΓ.base y ∈ (PrimeSpectrum.zeroLocus {φ.hom (toricMonomial k r)} :
        Set (PrimeSpectrum Γ(X, ⊤)))
    rw [coe_support_monoidToricBoundary]
    show PrimeSpectrum.comap φ.hom (X.toSpecΓ.base y) ∈ PrimeSpectrum.zeroLocus _ ↔
      X.toSpecΓ.base y ∈ PrimeSpectrum.zeroLocus _
    have e1 := (PrimeSpectrum.mem_zeroLocus (X.toSpecΓ.base y : PrimeSpectrum Γ(X, ⊤))
      {φ.hom (toricMonomial k r)}).trans Set.singleton_subset_iff
    have e2 := (PrimeSpectrum.mem_zeroLocus
      (PrimeSpectrum.comap φ.hom (X.toSpecΓ.base y : PrimeSpectrum Γ(X, ⊤)))
      {toricMonomial k r}).trans Set.singleton_subset_iff
    exact e2.trans (Iff.trans Iff.rfl e1.symm)
  rw [h1, hm]
  exact Scheme.toSpecΓ_preimage_zeroLocus X {∏ i, v i}

private theorem comap_monoidToricBoundary_eq_suppIdeal {k : Type u} [Field k] {B X : Scheme.{u}}
    (ι : X ⟶ B) [Smooth ι] (f : X ⟶ Spec (.of k)) {r : ℕ} (v : ULift.{u} (Fin r) → Γ(X, ⊤))
    (D : Mori.Divisor B)
    [Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(X, ⊤)))]
    (hD : ι.base ⁻¹' (D.supp : Set B) = X.zeroLocus {∏ i, v i}) :
    (monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).comap
      (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(X, ⊤))) =
      D.suppIdeal.comap ι := by
  have h1 := Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth ι D.supp
    (⟨ι.base ⁻¹' (D.supp : Set B), D.supp.isClosed.preimage ι.continuous⟩ :
      TopologicalSpace.Closeds X) rfl
  rw [Mori.DivisorWithCoeffs.suppIdeal, h1]
  unfold monoidToricBoundary
  refine Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth _ _ _ ?_
  have := preimage_support_monoidToricBoundary f v
  unfold monoidToricBoundary at this
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact hD.trans this.symm

/-- Membership in the zero locus of a section over an open `V`, for a point of `V`, can be tested
in the open subscheme `V`. -/
private theorem mem_zeroLocus_iff_of_mem {B : Scheme.{u}} (V : B.Opens) (f : Γ(B, V))
    (x : V.toScheme) :
    x.1 ∈ B.zeroLocus {f} ↔ x ∈ V.toScheme.zeroLocus {V.topIso.inv.hom f} := by
  rw [Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Scheme.mem_basicOpen B f x.1 x.2,
    Scheme.mem_basicOpen V.toScheme (U := (⊤ : V.toScheme.Opens)) _ x trivial,
    Helpers_lem_tsr_snc_chart_exists.germ_topIso_inv V x f]
  refine not_congr ⟨fun h => h.map ((V.stalkIso x).inv.hom), fun h => ?_⟩
  have := h.map ((V.stalkIso x).hom.hom)
  rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at this

/-- Every point `b` of an SNC base `(B, D)` over a perfect field has a base chart
`(V, u_1, …, u_r)` with `r` the number of irreducible components `D_1, …, D_r` of `D` through
`b` (enumerated by `e`) and `V(u_i) = D_i ∩ V` for each `i`. -/
@[mmp "lem_tzn1_base_chart_exists"]
public theorem exists_isBaseChart {k : Type u} [Field k] [PerfectField k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} (hD : IsSNCBase sB D) (b : B) :
    ∃ (V : B.Opens) (r : ℕ) (u : Fin r → Γ(B, V))
      (e : Fin r ≃ {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}),
      IsBaseChart sB D b V u ∧
        ∀ i, B.zeroLocus {u i} ∩ (V : Set B) = (e i).1.support ∩ (V : Set B) := by
  classical
  haveI hvar : AlgebraicGeometry.IsVariety k sB := hD.isVariety
  haveI : Smooth sB := (Mori.isSmoothScheme_iff sB).mp hD.isSmoothScheme
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  -- a closed point `p` in the closure of `b`
  obtain ⟨p, hbp, hp⟩ : ∃ p : B, b ⤳ p ∧ IsClosed ({p} : Set B) := by
    obtain ⟨p, hpc, hp⟩ := isClosed_closure.exists_closed_singleton
      (S := closure ({b} : Set B)) ⟨b, subset_closure rfl⟩
    exact ⟨p, specializes_iff_mem_closure.mpr hpc, hp⟩
  obtain ⟨n₀, z₀, jj, hz₀, hjj, hI⟩ := hD.isSNCDivisor.2.2 p hp
  -- the components through `b`
  haveI : Finite {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} :=
    Finite.of_injective (fun E => (⟨E.1, E.2.1⟩ : D.support))
      (fun E E' hEE' => Subtype.ext (Subtype.mk.inj hEE'))
  obtain ⟨r, ⟨eqv⟩⟩ : ∃ r : ℕ, Nonempty (Fin r ≃
      {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  have hpE : ∀ E : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support},
      p ∈ E.1.support := fun E => hbp.mem_closed E.1.idealSheaf.support.isClosed E.2.2
  let ιp : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} →
      {E : Mori.PrimeDivisor B // E ∈ D.support ∧ p ∈ E.support} :=
    fun E => ⟨E.1, E.2.1, hpE E⟩
  have hιp : Function.Injective ιp := fun E E' h => Subtype.ext (Subtype.mk.inj h)
  -- local equations of the components through `b` near `p`
  have hloc : ∀ E : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support},
      ∃ (U : B.Opens) (hpU : p ∈ U) (f : Γ(B, U)),
        (B.presheaf.germ U p hpU).hom f = z₀ (jj (ιp E)) ∧
        ∀ (W' : B.affineOpens) (hWU : W'.1 ≤ U), E.1.idealSheaf.ideal W' =
          Ideal.span {(B.presheaf.map (homOfLE hWU).op).hom f} :=
    fun E => by
      obtain ⟨U, hU, hpU, f, hg, -, hW⟩ :=
        MMP.IdealSheafData.exists_isAffineOpen_germ_eq_and_ideal_eq_span_singleton
          E.1.idealSheaf (hI (ιp E))
      exact ⟨U, hpU, f, hg, hW⟩
  choose U hpU f hfg hfI using hloc
  -- the components not through `b`
  let T : Finset (Mori.PrimeDivisor B) := D.support.filter fun E => b ∉ E.support
  let Fc : TopologicalSpace.Closeds B := T.sup fun E => E.idealSheaf.support
  have hbFc : b ∉ (Fc : Set B) := by
    rw [TopologicalSpace.Closeds.coe_finset_sup]
    simp only [Finset.sup_set_eq_biUnion, Finset.coe_biUnion, Function.comp_apply, Set.mem_iUnion]
    rintro ⟨E, hE, hbE⟩
    exact (Finset.mem_filter.mp hE).2 hbE
  have hFc : ∀ E ∈ D.support, b ∉ E.support → (E.idealSheaf.support : Set B) ⊆ Fc :=
    fun E hE hbE =>
    (Finset.le_sup (f := fun E : Mori.PrimeDivisor B => E.idealSheaf.support)
      (Finset.mem_filter.mpr ⟨hE, hbE⟩) : E.idealSheaf.support ≤ Fc)
  -- a neighbourhood of `p` on which all the local equations are defined
  let W : B.Opens := ⨅ E, U E
  have hpW : p ∈ W := by
    change p ∈ ((⨅ E, U E : B.Opens) : Set B)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun E => hpU E
  have hWU : ∀ E, W ≤ U E := fun E => iInf_le U E
  obtain ⟨s, hs, hsf⟩ : ∃ s : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} →
      Γ(B, W), (∀ E, (B.presheaf.germ W p hpW).hom (s E) = z₀ (jj (ιp E))) ∧
      ∀ E, s E = (B.presheaf.map (homOfLE (hWU E)).op).hom (f E) := by
    refine ⟨fun E => (B.presheaf.map (homOfLE (hWU E)).op).hom (f E), fun E => ?_, fun E => rfl⟩
    rw [← hfg E]
    exact B.presheaf.germ_res_apply (homOfLE (hWU E)) p hpW (f E)
  -- smoothness of the coordinates near `p`
  obtain ⟨U₂, hxU₂, hsm⟩ := exists_smooth_homOfVector_open' sB W ⟨p, hpW⟩ hp (t := z₀) hz₀
    (σ := ULift.{u} (Fin r)) (fun a => s (eqv a.down)) (fun a => jj (ιp (eqv a.down)))
    (fun a a' haa => ULift.ext (eqv.injective (hιp (hjj haa)))) (fun a => hs _)
  -- the neighbourhood of `b`
  let V : B.Opens := W.ι ''ᵁ U₂ ⊓ Fc.compl
  have hbV₂ : b ∈ W.ι ''ᵁ U₂ := hbp.mem_open (W.ι ''ᵁ U₂).isOpen ⟨⟨p, hpW⟩, hxU₂, rfl⟩
  have hbV : b ∈ V := ⟨hbV₂, hbFc⟩
  have hVW : V ≤ W := fun y hy => by
    obtain ⟨x', -, rfl⟩ := hy.1
    exact x'.2
  have hV : ∀ y : V, (⟨y.1, hVW y.2⟩ : W) ∈ U₂ := fun y => by
    obtain ⟨x', hx', hxy⟩ := y.2.1
    have : x' = ⟨y.1, hVW y.2⟩ := Subtype.ext hxy
    exact this ▸ hx'
  have hsm' := Helpers_lem_tsr_snc_chart_exists.smooth_homOfVector_restrict sB W V hVW U₂ hV
    (σ := ULift.{u} (Fin r)) (fun a => s (eqv a.down)) hsm
  have hVU : ∀ E, V ≤ U E := fun E => hVW.trans (hWU E)
  let fV : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} → Γ(B, V) :=
    fun E => (B.presheaf.map (homOfLE (hVU E)).op).hom (f E)
  have hzs : ∀ E, (B.presheaf.map (homOfLE hVW).op).hom (s E) = fV E := fun E => by
    rw [hsf]
    change (B.presheaf.map _).hom ((B.presheaf.map _).hom (f E)) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hfV : ∀ E (W' : B.affineOpens) (hW'V : W'.1 ≤ V), E.1.idealSheaf.ideal W' =
      Ideal.span {(B.presheaf.map (homOfLE hW'V).op).hom (fV E)} := fun E W' hW'V => by
    rw [hfI E W' (hW'V.trans (hVU E))]
    congr 2
    change _ = (B.presheaf.map _).hom ((B.presheaf.map _).hom (f E))
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  let u : Fin r → Γ(B, V) := fun a => fV (eqv a)
  have hz : ∀ a, V.ι.base ⁻¹' ((eqv a).1.idealSheaf.support : Set B) =
      V.toScheme.zeroLocus {V.topIso.inv.hom (u a)} := fun a =>
    Helpers_lem_tsr_snc_chart_exists.preimage_support_eq_zeroLocus (eqv a).1.idealSheaf V _
      (hfV (eqv a))
  have hvec : (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down)) =
      fun a => V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s (eqv a.down))) :=
    funext fun a => by rw [hzs]
  have hsmooth : Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun i : ULift.{u} (Fin r) => V.topIso.inv.hom (u i.down))) := by
    rw [hvec]; exact hsm'
  have hcover : ∀ E ∈ D.support, (∃ a, (eqv a).1 = E) ∨
      V.ι.base ⁻¹' (E.idealSheaf.support : Set B) = ∅ := fun E hE => by
    by_cases hbE : b ∈ E.support
    · exact Or.inl ⟨eqv.symm ⟨E, hE, hbE⟩, by rw [Equiv.apply_symm_apply]⟩
    · refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
      exact y.2.2 (hFc E hE hbE hy)
  have hsupp : V.ι.base ⁻¹' (D.supp : Set B) = V.toScheme.zeroLocus
      {∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down)} := by
    have hprod : ∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down) =
        ∏ a : Fin r, V.topIso.inv.hom (u a) :=
      Fintype.prod_equiv Equiv.ulift _ _ fun i => rfl
    have hsuppD : (D.supp : Set B) = ⋃ E ∈ D.support, (E.idealSheaf.support : Set B) := by
      rw [Mori.DivisorWithCoeffs.supp, TopologicalSpace.Closeds.coe_finset_sup]
      simp [Finset.sup_set_eq_biUnion]
    rw [hprod, Helpers_lem_tsr_snc_chart_exists.zeroLocus_prod_eq_iUnion, hsuppD,
      Set.preimage_iUnion₂]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨E, hE, hy⟩
      rcases hcover E hE with ⟨a, rfl⟩ | h
      · exact ⟨a, (hz a) ▸ hy⟩
      · rw [h] at hy; exact absurd hy (Set.notMem_empty _)
    · rintro ⟨a, hy⟩
      exact ⟨(eqv a).1, (eqv a).2.1, (hz a).symm ▸ hy⟩
  have hsmooth' := smooth_toSpecΓ_comp_eval₂ (V.ι ≫ sB) _ hsmooth
  refine ⟨V, r, u, eqv, ⟨hbV, hsmooth', ?_⟩, ?_⟩
  · haveI := hsmooth'
    exact comap_monoidToricBoundary_eq_suppIdeal V.ι (V.ι ≫ sB) _ D hsupp
  · intro a
    ext y
    constructor
    · rintro ⟨hy1, hyV⟩
      refine ⟨?_, hyV⟩
      have h1 := (mem_zeroLocus_iff_of_mem V (u a) ⟨y, hyV⟩).mp hy1
      have h2 : (⟨y, hyV⟩ : V.toScheme) ∈ V.ι.base ⁻¹' ((eqv a).1.idealSheaf.support : Set B) := by
        rw [hz a]; exact h1
      exact h2
    · rintro ⟨hy1, hyV⟩
      refine ⟨?_, hyV⟩
      have h2 : (⟨y, hyV⟩ : V.toScheme) ∈ V.ι.base ⁻¹' ((eqv a).1.idealSheaf.support : Set B) :=
        hy1
      rw [hz a] at h2
      exact (mem_zeroLocus_iff_of_mem V (u a) ⟨y, hyV⟩).mpr h2

end MMP
