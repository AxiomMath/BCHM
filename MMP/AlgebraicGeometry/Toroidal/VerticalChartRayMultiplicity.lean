module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Vertical
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackGenericPointDimension
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.RingTheory.MonoidAlgebra.MonomialValuationSingle
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.AlgebraicGeometry.Toric.Divisor.IsPrimeDivisor
public import MMP.AlgebraicGeometry.Toric.Divisor.Valuation
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Divisor.PullbackColength

/-!
# Multiplicities of the rays of a vertical toroidal chart

Let `f : X → B` be a dominant morphism from a normal variety to a smooth variety `B` with a
reduced snc divisor `D_B = ∑_i D_i`, and let a toroidal chart of `f` at a point `x ∈ X` be given,
with snc chart `(q : V → B, b', z, i)`, vertical cone `(σ, φ)` and data `(W, p, w, c)`, such that
the point `s = pr_{X_σ}(c(w))` lies on the closed orbit `V(𝔪_σ)` of the affine toric variety
`X_σ`. For a ray `ρ ∈ σ(1)` with primitive generator `v_ρ` write `φ(v_ρ) = m_ρ e_{j(ρ)}`, where
`e_j` is the `j`-th standard basis vector. Then there is a prime divisor `E ⊆ f⁻¹(D_{i(j(ρ))})`
of `X` with `m_ρ = ord_E(f^* D_{i(j(ρ))})`.

Write `j = j(ρ)`. The point `s` lies on the toric divisor `D_ρ`. A component `Z'` of the
preimage of `D_ρ` under the smooth morphism `h = pr_{X_σ} ∘ c : W → X_σ` passing through `w` has
`ord_{Z'}(h^* div χ^{φ^* e_j^*}) = ⟨φ^* e_j^*, v_ρ⟩ = m_ρ`, and `h^* div χ^{φ^* e_j^*}` is the
pull-back of `f^* D_{i(j)}` along the étale morphism `g = pr_X ∘ p`; the closure `E` of the image
of the generic point of `Z'` is a prime divisor of `X` with `ord_E(f^* D_{i(j)}) = m_ρ`.

## Main results

* `ToroidalChart.exists_primeDivisor_coeff_eq_of_isVertical`: for a ray `ρ` of a vertical cone with
  `φ(v_ρ) = m_ρ e_j`, some prime divisor `E ⊆ f⁻¹(D_{i(j)})` has `ord_E(f^* D_{i(j)}) = m_ρ`.

## Implementation notes

* The rays of `σ` are taken with respect to the evaluation pairing of `Module.Dual ℤ N`, and the
  primitive generator `v` of a ray `ρ` is recorded by its defining property, as in
  `PointedCone.IsVertical`. The decomposition `φ(v) = m e_j` is any equation
  `c.φ v = Pi.single j m`; by verticality `φ(v) ≠ 0`, so `j` and `m` are determined by `v`.
* The component `D_{i(j)}` is the prime divisor `(c.i j).1` of `B`, regarded as the divisor
  `Finsupp.single (c.i j).1 1`. Its pull-back `f^* D_{i(j)}` is any divisor `G` with
  `Mori.Divisor.IsPullback`; it exists because `D_{i(j)}` is Cartier on the smooth `B` and `f` is
  dominant, and `ToroidalChart.exists_primeDivisor_coeff_eq_of_isVertical` is stated for every
  divisor `G` satisfying `Mori.Divisor.IsPullback`.
* `V(𝔪_σ)` is `PrimeSpectrum.zeroLocus` of `orbitIdeal k ℝ id σ σ` in `X_σ = Spec k[P_σ]`.
* For a component `D_α` of `D_B`, the coefficient of the pull-back `f^* D_α` along a prime
  divisor `E` with generic point `η` is the colength of `𝒪_{X,η}` modulo the stalk at `η` of the
  inverse image of the ideal of `D_α` (`Mori.Divisor.IsPullback.coeff_single_eq_length`). Let `ζ`
  be the generic point of `Z'`, which maps to `η`. Since `𝒪_{X,η} → 𝒪_{W,ζ}` is a local
  homomorphism of discrete valuation rings with `𝔪_η 𝒪_{W,ζ} = 𝔪_ζ` (étale), as is
  `𝒪_{X_σ,D_ρ} → 𝒪_{W,ζ}` (smooth, at the generic point of a component of `h⁻¹(D_ρ)`), colengths
  are computed on `W`, where the inverse image of `D_α` is cut out by `h^# χ^{φ^* e_j^*}`.
* The instances `IsLocallyNoetherian` and `IsNormal` on `X` and `B`, which follow from the
  hypotheses that `X` is a normal variety and `(B, D_B)` is an snc pair, are needed to state
  `Mori.Divisor.IsPullback`.
* Abramovich and Karu also assume that the toroidal boundary `D_X` of `X` is reduced and that `x`
  is a closed point; neither hypothesis is used, and both are omitted. The base field is an
  arbitrary field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite

universe u

namespace MMP

open MMP.Mori

/-! ### The multiplicity argument -/

/-- Let `g : W ⟶ X` be étale, `h : W ⟶ Y` smooth, and `pV : W ⟶ V` with `g ≫ f = pV ≫ q`, where
the pull-back of the prime divisor `P` to `V` is cut out by `z0` and `pV^* z0 = h^* a`. If `ζ` is
the generic point of a component of `h⁻¹(F)` and `a` vanishes to order `m > 0` along the prime
divisor `F` of `Y`, then the closure of `g(ζ)` is a prime divisor `E` of `X` with
`ord_E(f^*P) = m`. -/
private theorem exists_primeDivisor_coeff_eq_core
    {X B Y V W : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B]
    [IsNormal B] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral W] [IsAffine V]
    (hsm : HasPrincipalLocalEquations B) (f : X ⟶ B) (P : MMP.Mori.PrimeDivisor B)
    (g : W ⟶ X) [Etale g] (q : V ⟶ B) (pV : W ⟶ V) (hfg : g ≫ f = pV ≫ q) (z0 : Γ(V, ⊤))
    (hq : P.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0}))
    (h : W ⟶ Y) [Smooth h] (a : Γ(Y, ⊤)) (hza : pV.appTop z0 = h.appTop a)
    (F : MMP.Mori.PrimeDivisor Y) {Z' : Set W}
    (hZ' : Maximal (fun T : Set W => IsIrreducible T ∧ T ⊆ h.base ⁻¹' (F.support : Set Y)) Z')
    {ζ : W} (hζ : IsGenericPoint ζ Z') (m : ℕ) (hm : 0 < m)
    (ha : (Y.presheaf.germ ⊤ F.genericPoint trivial).hom a ≠ 0)
    (hlen : (Module.length F.localRing
      (F.localRing ⧸ Ideal.span {(Y.presheaf.germ ⊤ F.genericPoint trivial).hom a})).toNat = m) :
    ∃ E : MMP.Mori.PrimeDivisor X, (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B) ∧
      ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single P (1 : ℤ) : Divisor B))
        (G : Divisor X), Divisor.IsPullback f (Finsupp.single P (1 : ℤ)) hD G →
          G.coeff E = m := by
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g
  have hFη : IsGenericPoint F.genericPoint (F.support : Set Y) :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure F).symm
  have hηζ : h.base ζ = F.genericPoint :=
    Flat.apply_eq_of_isGenericPoint_of_maximal h hFη hZ' hζ
  have hmap_h := Smooth.map_maximalIdeal_stalkMap_eq_of_isGenericPoint_of_maximal h hFη hZ' hζ
  have hdim_W : ringKrullDim (W.presheaf.stalk ζ) =
      ringKrullDim (Y.presheaf.stalk F.genericPoint) :=
    Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal h hFη hZ' hζ
  have hdimF : ringKrullDim (Y.presheaf.stalk F.genericPoint) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, F.coheight_genericPoint]
    rfl
  have hR'dvr : IsDiscreteValuationRing (Y.presheaf.stalk (h.base ζ)) := by
    rw [hηζ]; exact F.isDiscreteValuationRing_localRing
  have ha' : (Y.presheaf.germ ⊤ (h.base ζ) trivial).hom a ≠ 0 := by
    rw [hηζ]; exact ha
  have hlen' : (Module.length (Y.presheaf.stalk (h.base ζ)) (Y.presheaf.stalk (h.base ζ) ⧸
      Ideal.span {(Y.presheaf.germ ⊤ (h.base ζ) trivial).hom a})).toNat = m := by
    rw [hηζ]; exact hlen
  haveI : IsNoetherianRing (W.presheaf.stalk ζ) := inferInstance
  have hS_not_field : ¬ IsField (W.presheaf.stalk ζ) := by
    intro hF
    have h0 := ringKrullDim_eq_zero_of_isField hF
    rw [hdim_W, hdimF] at h0
    exact one_ne_zero h0
  haveI hSdvr : IsDiscreteValuationRing (W.presheaf.stalk ζ) := by
    refine ((IsDiscreteValuationRing.TFAE _ hS_not_field).out 1 5).mpr ?_
    obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (h.base ζ))
    refine ⟨⟨(h.stalkMap ζ).hom ϖ', ?_⟩⟩
    rw [← hmap_h, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ').mp hϖ',
      Ideal.map_span, Set.image_singleton]
  have hmap_g := FormallyUnramified.map_maximalIdeal_stalkMap_eq g ζ
  have hdimR : ringKrullDim (X.presheaf.stalk (g.base ζ)) = 1 := by
    have h3 : ringKrullDim (W.presheaf.stalk ζ) = ringKrullDim (X.presheaf.stalk (g.base ζ)) :=
      ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq (g.stalkMap ζ).hom (Flat.stalkMap g ζ)
        hmap_g
    rw [← h3, hdim_W, hdimF]
  have hcoh : Order.coheight (g.base ζ) = 1 := by
    have := ringKrullDim_stalk_eq_coheight (g.base ζ)
    rw [hdimR] at this
    exact_mod_cast this.symm
  set E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (g.base ζ) hcoh with hEdef
  have hgen : E.genericPoint = g.base ζ :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh
  have hgen' : MMP.Mori.PrimeDivisor.genericPoint E = g.base ζ := hgen
  have hRdvr : IsDiscreteValuationRing (X.presheaf.stalk (g.base ζ)) := by
    have key : ∀ y : X, MMP.Mori.PrimeDivisor.genericPoint E = y →
        IsDiscreteValuationRing (X.presheaf.stalk y) := by
      rintro y rfl
      exact MMP.Mori.PrimeDivisor.isDiscreteValuationRing_localRing E
    exact key _ hgen'
  set I := P.idealSheaf.comap f with hI
  set J := IdealSheafData.stalk I (g.base ζ) with hJdef
  have hJ : J.map (g.stalkMap ζ).hom =
      Ideal.span {(h.stalkMap ζ).hom ((Y.presheaf.germ ⊤ (h.base ζ) trivial).hom a)} := by
    rw [hJdef, ← IdealSheafData.stalk_comap I g ζ, hI, ← Scheme.IdealSheafData.comap_comp, hfg,
      Scheme.IdealSheafData.comap_comp, hq]
    have := MMP.stalk_comap_eq_span (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})) pV
      ⟨⊤, isAffineOpen_top V⟩ (s := z0)
      (by rw [Scheme.IdealSheafData.ofIdealTop_ideal]; simp) (z := ζ) trivial
    rw [this]
    congr 2
    have e := Scheme.Hom.germ_stalkMap_apply h ⊤ ζ trivial a
    refine Eq.trans ?_ e.symm
    exact congrArg _ hza
  have hnat := congrArg ENat.toNat
    (length_quotient_eq_of_map_eq_span (g.stalkMap ζ).hom (h.stalkMap ζ).hom hmap_g hmap_h ha' hJ)
  rw [hlen'] at hnat
  have hηI : g.base ζ ∈ I.support := by
    by_contra hn
    have hJtop : J = ⊤ := (IdealSheafData.stalk_eq_top_iff_notMem_support I _).mpr hn
    rw [hJtop] at hnat
    have := length_quotient_top_toNat (X.presheaf.stalk (g.base ζ))
    omega
  refine ⟨E, ?_, ?_⟩
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, hgen]
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
    · have h1 : g.base ζ ∈ (I.support : Set X) := hηI
      rw [hI, Scheme.IdealSheafData.support_comap] at h1
      exact h1
    · exact P.idealSheaf.support.isClosed.preimage f.base.hom.continuous
  · intro hD G hG
    have h1 := Divisor.IsPullback.coeff_single_eq_length hsm f P hD hG E
    rw [hgen'] at h1
    rw [h1]
    exact_mod_cast hnat

/-! ### The toric divisor of a ray -/

/-- The affine toric variety of a rational polyhedral cone is locally Noetherian. -/
private theorem isLocallyNoetherian_affineToricVariety {k : Type u} [Field k] {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) :
    IsLocallyNoetherian (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))) := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  set P := toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)) with hP
  have hfg : P.FG := fg_toricMonoid p hσ
  haveI : Algebra.FiniteType k (supportedSubalgebra k P) := by
    obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
      obtain ⟨m, hmG, rfl⟩ := hf
      have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
      rw [AddMonoidAlgebra.of'_apply]
      show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
      rw [AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨m, hmP, rfl⟩
    · intro f hf
      have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
      rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
      have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
          (Algebra.adjoin k (↑(hGfin.toFinset.image
            (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rw [← hG] at hm
        induction hm using AddSubmonoid.closure_induction with
        | mem x hx =>
          refine Algebra.subset_adjoin ?_
          simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
          exact ⟨x, hx, rfl⟩
        | zero =>
          have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
          exact Subalgebra.one_mem _
        | add x y hx hy ihx ihy =>
          have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
          rw [this]
          exact Subalgebra.mul_mem _ ihx ihy
      exact hle hf'
  haveI : IsNoetherianRing (supportedSubalgebra k P) := Algebra.FiniteType.isNoetherianRing k _
  exact isLocallyNoetherian_Spec.mpr inferInstance

/-- The order of vanishing of a monomial along a toric divisor, as a colength. -/
private theorem exists_primeDivisor_length_eq_toric
    {k : Type u} [Field k] {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) (hρ : PointedCone.IsRayOf p ρ σ) {v : N}
    (hv : TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v))
    (hρv : ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v})
    [IsNormal (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))]
    (m' : M) (c : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
    (hc : (c : AddMonoidAlgebra k M) = AddMonoidAlgebra.single m' 1)
    (a : Γ(affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)), ⊤))
    (ha : a = (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom c) :
    ∃ F : MMP.Mori.PrimeDivisor (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))),
      F.idealSheaf = toricDivisor k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (ρ : Set (ℝ ⊗[ℤ] N)) ∧
      (((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤ F.genericPoint
        trivial).hom a ≠ 0) ∧
      ((Module.length F.localRing (F.localRing ⧸ Ideal.span
        {((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤ F.genericPoint
          trivial).hom a})).toNat : ℤ) = p m' v := by
  classical
  obtain ⟨F, hF⟩ := PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor p hσ hσs
    hρ k
  let Y := affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  haveI : IsIntegral Y := inferInstance
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : (AddMonoidAlgebra.single m' (1 : k) : AddMonoidAlgebra k M) = 0 := by
      rw [← hc, h0]; rfl
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h1)
  have hger : ∀ x : Y, (Y.presheaf.germ ⊤ x trivial).hom a ≠ 0 := by
    intro x h0
    have h1 : a = 0 := germ_injective_of_isIntegral Y (U := ⊤) x trivial (by rw [h0, map_zero])
    rw [ha] at h1
    exact hc0 ((ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (supportedSubalgebra k
        (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv).1 (h1.trans (map_zero _).symm))
  refine ⟨F, hF, hger _, ?_⟩
  let s : RationalFunctions Y :=
    rationalFunctionsPresheafTopEquiv Y (((toRationalFunctionsPresheaf Y).app (op ⊤)).hom a)
  have hsU : IsUnit s := Pi.isUnit_iff.mpr fun Z => by
    have hne := hger (componentGenericPoint Y Z)
    obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk Y Z).mul_inv_cancel hne
    exact IsUnit.of_mul_eq_one b hb
  have hφ : (hsU.unit : RationalFunctions Y) *
      rationalFunctionsPresheafTopEquiv Y (((toRationalFunctionsPresheaf Y).app (op ⊤)).hom
        ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom
          (1 : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))) =
      rationalFunctionsPresheafTopEquiv Y (((toRationalFunctionsPresheaf Y).app (op ⊤)).hom
        ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom c)) := by
    rw [map_one, map_one, map_one, mul_one, IsUnit.unit_spec]
    simp only [s, ha]
  haveI hnt : Nontrivial (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    IsDomain.toNontrivial
  have hone0 : (1 : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) ≠ 0 :=
    @one_ne_zero _ _ _ ⟨fun h => (not_nontrivial_iff_subsingleton.mpr ⟨fun a b => by
      rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩) hnt⟩
  have hord := PointedCone.IsRayOf.ord_eq_monomialValuation p hσ hρ hv hρv F hF
    (FractionRing (AddMonoidAlgebra k M)) c 1 hone0 hsU.unit hφ
  have hone : (((1 : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :
      AddMonoidAlgebra k M)) = 1 := rfl
  rw [hone, hc, map_one, div_one, monomialValuation_single k p v (one_mem _) m'] at hord
  have h1 : F.ord hsU.unit = p m' v := by exact_mod_cast hord
  have hcomp : (hsU.unit : RationalFunctions Y) F.component =
      F.toComponent.hom ((Y.presheaf.germ ⊤ F.genericPoint trivial).hom a) :=
    (TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf (U := ⊤) (y := F.genericPoint)
      trivial F.specializes_genericPoint a).symm
  have h2 := F.valuation_component hsU.unit
  rw [hcomp, valuation_toComponent_eq_length F (hger _)] at h2
  rw [← h1]
  exact WithZero.exp_injective h2

/-! ### Auxiliary results on the chart -/

/-- The prime divisors of the base of an snc pair have principal local equations. -/
private theorem hasPrincipalLocalEquations_of_isSNCPair {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} (hD : IsSNCPair sB D) [IsLocallyNoetherian B]
    [IsNormal B] : HasPrincipalLocalEquations B := by
  haveI := hD.isVariety
  haveI : LocallyOfFinitePresentation sB :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sB)).mpr inferInstance
  have hsm : Smooth sB := (isSmoothScheme_iff sB).mp hD.isSmoothScheme
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hD.isVariety, hsm⟩
  obtain ⟨-, hloc, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB
  exact hloc

/-- The pull-back along a toric morphism of a character is a character. -/
private theorem toricMorphism_appTop_inv {k : Type u} [Field k] {M M' N N' : Type}
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ} (φ : N →ₗ[ℤ] N') (ψ : M' →ₗ[ℤ] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (hσ : Set.MapsTo (φ.baseChange ℝ) σ σ') (x : supportedSubalgebra k (toricMonoid ℝ p' σ')) :
    ∃ y : supportedSubalgebra k (toricMonoid ℝ p σ),
      (y : AddMonoidAlgebra k M) = AddMonoidAlgebra.mapDomain ψ (x : AddMonoidAlgebra k M') ∧
      ConcreteCategory.hom (toricMorphism k ℝ φ ψ hφψ hσ).appTop
        (ConcreteCategory.hom
          (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ p' σ')))).inv x) =
      ConcreteCategory.hom
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ p σ)))).inv y := by
  obtain ⟨F, hF, hFx⟩ : ∃ F : CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p' σ')) ⟶
      CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p σ)),
      toricMorphism k ℝ φ ψ hφψ hσ = Spec.map F ∧
        ∀ x, ((F.hom x : supportedSubalgebra k (toricMonoid ℝ p σ)) : AddMonoidAlgebra k M) =
          AddMonoidAlgebra.mapDomain ψ (x : AddMonoidAlgebra k M') :=
    ⟨_, rfl, fun x => rfl⟩
  refine ⟨F.hom x, hFx x, ?_⟩
  rw [hF]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality F) x).symm

/-- A point of the closed orbit `V(𝔪_σ)` lies on the toric divisor `D_ρ` of a ray `ρ` of `σ`. -/
private theorem mem_support_of_mem_zeroLocus_orbitIdeal {k : Type u} [Field k] {M N : Type}
    [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {σ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hρσ : (ρ : Set (ℝ ⊗[ℤ] N)) ⊆ (σ : Set (ℝ ⊗[ℤ] N)))
    (F : MMP.Mori.PrimeDivisor (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
    (hF : F.idealSheaf = toricDivisor k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (ρ : Set (ℝ ⊗[ℤ] N)))
    (s : affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))
    (hs : s ∈ PrimeSpectrum.zeroLocus
      (orbitIdeal k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (σ : Set (ℝ ⊗[ℤ] N)) :
        Set (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))) :
    s ∈ (F.support : Set (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) := by
  have hsupp : (F.support : Set (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) =
      PrimeSpectrum.zeroLocus (orbitIdeal k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (ρ : Set (ℝ ⊗[ℤ] N)) :
        Set (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))))) := by
    change SetLike.coe F.idealSheaf.support = _
    rw [hF]
    simp [toricDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hle : orbitIdeal k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (ρ : Set (ℝ ⊗[ℤ] N)) ≤
      orbitIdeal k ℝ p (σ : Set (ℝ ⊗[ℤ] N)) (σ : Set (ℝ ⊗[ℤ] N)) := by
    unfold orbitIdeal
    refine Ideal.span_mono (Set.preimage_mono (Set.image_mono ?_))
    rintro m ⟨hm, u, hu, hne⟩
    exact ⟨hm, u, hρσ hu, hne⟩
  rw [hsupp]
  exact PrimeSpectrum.zeroLocus_anti_mono (fun x hx => hle hx) hs

/-- The `j`-th coordinate `z_j` of the snc chart pulled back to `W` is the pull-back along
`c.c ≫ pr₁ : W ⟶ X_σ` of the character `χ^{φ^* e_j^*}`. -/
private theorem exists_coordinate_section {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X} {x : X}
    (c : ToroidalChart sB DB f DX x) (j : Fin c.n) :
    letI := c.addCommGroup
    ∃ cj : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))),
      (cj : AddMonoidAlgebra k (Module.Dual ℤ c.N)) =
        AddMonoidAlgebra.single (c.φ.dualMap (LinearMap.proj j)) 1 ∧
      (c.p ≫ pullback.snd _ _).appTop (c.z j) =
        (c.c ≫ pullback.fst _ _).appTop (ConcreteCategory.hom
          (Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv cj) := by
  classical
  letI := c.addCommGroup
  have e1 := comp_pullback_snd_appTop_of_homOfVector _ _ _ _ _ c.c (ULift.up j)
  obtain ⟨y, hy1, hy2⟩ := toricMorphism_appTop_inv (k := k) (p := LinearMap.id)
    (p' := LinearMap.id) c.φ c.φ.dualMap (fun _ _ => rfl) c.mapsTo
    ⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact fun _ hu => hu j⟩
  refine ⟨y, ?_, ?_⟩
  · rw [hy1]
    change AddMonoidAlgebra.mapDomain ⇑c.φ.dualMap
      (AddMonoidAlgebra.single (LinearMap.proj j) (1 : k)) = _
    exact AddMonoidAlgebra.mapDomain_single
  · exact (congrArg (fun F => ConcreteCategory.hom (Scheme.Hom.appTop F) (c.z j))
      c.c_snd.symm).trans (e1.trans (congrArg (fun a => ConcreteCategory.hom
      (Scheme.Hom.appTop (c.c ≫ pullback.fst _ _)) a) hy2))

/-- **Multiplicities of the rays of a vertical toroidal chart.** Let `(B, D_B)` be an snc pair,
`f : X ⟶ B` a dominant morphism from a normal variety, and `c` a toroidal chart of `f` with
vertical cone `(c.σ, c.φ)` whose point `pr_{X_σ}(c.c(c.w))` lies in `V(𝔪_σ)`. If `ρ` is a ray of
`c.σ` with primitive generator `v` and `c.φ v = m e_j`, then some prime divisor `E` of `X`
contained in `f⁻¹(D_{i(j)})` has coefficient `m` in the pull-back `f^* D_{i(j)}`. -/
@[mmp "lem_tsr_ak_multiplicity_divides"]
public theorem ToroidalChart.exists_primeDivisor_coeff_eq_of_isVertical {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B] [IsNormal B]
    [IsDominant f] (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB))
    (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ c.φ →
    (c.c ≫ pullback.fst _ _).base c.w ∈
      PrimeSpectrum.zeroLocus
        (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
    ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
      TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
      ∀ (j : Fin c.n) (m : ℤ), c.φ v = Pi.single j m →
        ∃ E : Mori.PrimeDivisor X,
          (E.support : Set X) ⊆ f.base ⁻¹' ((c.i j).1.support : Set B) ∧
          ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
              DivisorWithCoeffs.supp (Finsupp.single (c.i j).1 1 : Divisor B))
            (G : Divisor X),
            Divisor.IsPullback f (Finsupp.single (c.i j).1 1 : Divisor B) hD G →
              G.coeff E = m := by
  classical
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  intro hvert hz ρ v hρ hv hρv j m hφv
  obtain ⟨cj, hcj1, hcj2⟩ := exists_coordinate_section c j
  obtain ⟨j', m', hm'pos, hφ'⟩ := hvert.1 ρ hρ v hv hρv
  have hmm : m' = m := by
    have h1 := congrFun (hφ'.symm.trans hφv) j'
    by_cases hj : j' = j
    · subst hj
      simpa using h1
    · simp [Pi.single_apply, hj] at h1
      omega
  have hmpos : 0 < m := hmm ▸ hm'pos
  haveI hnorm : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id
      c.isRationalPolyhedral c.salient
  haveI hnoeth : IsLocallyNoetherian (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    isLocallyNoetherian_affineToricVariety (k := k) LinearMap.id c.isRationalPolyhedral
  obtain ⟨F, hF, hga, hlen⟩ := exists_primeDivisor_length_eq_toric (k := k)
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral c.salient
    hρ hv hρv (c.φ.dualMap (LinearMap.proj j)) cj hcj1
    (ConcreteCategory.hom (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv cj) rfl
  have hpm : (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.φ.dualMap (LinearMap.proj j)) v = m := by
    simp [hφv]
  rw [hpm] at hlen
  have hlenN : (Module.length F.localRing (F.localRing ⧸ Ideal.span
      {((affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N))).presheaf.germ ⊤ F.genericPoint trivial).hom
        (ConcreteCategory.hom (Scheme.ΓSpecIso (.of (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv cj)})).toNat = m.toNat := by
    omega
  haveI hW : IsIntegral c.W := c.isVariety.toIsIntegral
  haveI hV : IsAffine c.V := c.isSNCChart.isAffine
  haveI hqE : Etale c.q := c.isSNCChart.etale
  haveI := c.etale_p
  haveI := c.etale_c
  haveI hzs := c.isSNCChart.smooth
  haveI hg : Etale (c.p ≫ pullback.fst f c.q) := inferInstance
  haveI hh : Smooth (c.c ≫ pullback.fst _ _) := inferInstance
  have hsm : HasPrincipalLocalEquations B := hasPrincipalLocalEquations_of_isSNCPair hB
  have hfg : (c.p ≫ pullback.fst f c.q) ≫ f = (c.p ≫ pullback.snd f c.q) ≫ c.q := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hρσ : (ρ : Set (ℝ ⊗[ℤ] c.N)) ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    obtain ⟨m0, _, hm0⟩ := hρ.1
    rw [hm0]
    exact Set.inter_subset_left
  have hwF := mem_support_of_mem_zeroLocus_orbitIdeal
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hρσ F hF _ hz
  obtain ⟨Z', ζ, hZ'max, hζ, -⟩ := exists_maximal_isIrreducible_isGenericPoint
    (F.idealSheaf.support.isClosed.preimage (c.c ≫ pullback.fst _ _).base.hom.continuous) hwF
  obtain ⟨E, hEs, hEc⟩ := exists_primeDivisor_coeff_eq_core hsm f (c.i j).1
    (c.p ≫ pullback.fst f c.q) c.q (c.p ≫ pullback.snd f c.q) hfg (c.z j)
    (c.isSNCChart.comap_idealSheaf j) (c.c ≫ pullback.fst _ _)
    (ConcreteCategory.hom (Scheme.ΓSpecIso (.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv cj) hcj2 F hZ'max hζ m.toNat (by omega) hga hlenN
  refine ⟨E, hEs, fun hD G hG => ?_⟩
  rw [hEc hD G hG]
  omega

end MMP
