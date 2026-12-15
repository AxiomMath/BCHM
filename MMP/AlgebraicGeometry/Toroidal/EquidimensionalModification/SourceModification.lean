module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.SmoothBaseChange
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheafChart
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.SncChartNormalizedBlowup
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.SncChartNormalizedBlowup

/-!
# The modification of the source over a toroidal chart

Let `f : X → B` be a morphism, `(B, D_B = ∑_{i ∈ I} D_i)` a variety with a divisor, `A ⊆ ℕ^I`
finite, and `π_X : X_A → X` the normalized blow-up of `f⁻¹𝓘_A · 𝒪_X`. Let a toroidal chart of `f`
at a point with respect to `(D_X, D_B)` be given, with snc chart `(q, b', z, i)` with `k`
coordinates, lattice `N`, cone `σ`, homomorphism `φ : N → ℤ^k`, étale neighbourhood
`p : W → X ×_B V` and étale `c : W → X_σ ×_{𝔸^k} V`. Let `ι : ℤ^k → ℤ^I`, `e_j ↦ e_{i(j)}`,
`A' = ι^*A`, `g = pr_X ∘ p : W → X`, `h = pr_{X_σ} ∘ c : W → X_σ`, and
`π : (X_σ)_{I_{φ^*A'}} → X_σ` the normalized blow-up of the monomial ideal `I_{φ^*A'}` of
`k[P_σ]`. Then `(X_σ)_{I_{φ^*A'}} ×_{X_σ} W ≅ X_A ×_X W` as `W`-schemes.

Both sides are the normalized blow-up of `W` along one ideal: `g` is étale and `h` is smooth,
normalized blow-ups commute with smooth base change, and
`g⁻¹(f⁻¹𝓘_A · 𝒪_X) · 𝒪_W = h⁻¹(I_{φ^*A'}) · 𝒪_W`.

## Main results

* `ToroidalChart.exists_iso_pullback_normalizedBlowUp_monomialIdeal`: the isomorphism
  `(X_σ)_{I_{φ^*A'}} ×_{X_σ} W ≅ X_A ×_X W` of `W`-schemes.

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support`, and `𝓘_A` is
  `monomialIdealSheaf Subtype.val A`; `f⁻¹𝓘_A · 𝒪_X` is `Scheme.IdealSheafData.comap`.
* An exponent vector `a ∈ ℕ^I` gives the character `ι^*a = ∑_j a_{i(j)} e_j^*` of `ℤ^k`, as in
  `IsSNCChart.exists_etale_pullback_normalizedBlowUp_monomialIdeal`, and `φ^*` is `φ.dualMap`. The
  ideal sheaf `I_{φ^*A'}` on `X_σ = Spec k[P_σ]` is `Scheme.IdealSheafData.ofIdealTop` of the
  monomial ideal `monomialIdeal` transported along `Scheme.ΓSpecIso`.
* The arguments `hIX` and `hIσ` are the finiteness conditions under which the normalized blow-ups
  `normalizedBlowUp` are formed.
* An isomorphism of `W`-schemes is an isomorphism `e` of the fibre products commuting with the
  second projections to `W`.
* The hypotheses that `f` is dominant, `X` normal, `B` smooth, `D_B` snc, `D_X` reduced, the point
  closed and `A` nonempty are not needed: the argument only uses that `g` is étale, `h` is smooth
  and the two inverse image ideals on `W` agree.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- A ring homomorphism between monoid algebras of the form `χ^m ↦ χ^{ψ m}` carries the monomial
ideal of `S ⊆ P` to the monomial ideal of `ψ '' S`. -/
private theorem map_monomialIdeal_of_mapDomain_aux {k : Type*} [CommSemiring k] {M M' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] (P : AddSubmonoid M) (P' : AddSubmonoid M')
    (ψ : M → M') (F : supportedSubalgebra k P →+* supportedSubalgebra k P')
    (hF : ∀ x, (F x : AddMonoidAlgebra k M') =
      AddMonoidAlgebra.mapDomain ψ (x : AddMonoidAlgebra k M))
    (S : Set M) (hS : S ⊆ P) :
    Ideal.map F (monomialIdeal k P S) = monomialIdeal k P' (ψ '' S) := by
  rw [monomialIdeal, monomialIdeal, Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨m, hm, hx⟩, rfl⟩
    refine ⟨ψ m, ⟨m, hm, rfl⟩, ?_⟩
    rw [hF, ← hx]
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]
  · rintro ⟨_, ⟨m, hm, rfl⟩, hy⟩
    refine ⟨⟨AddMonoidAlgebra.of' k M m, of'_mem_supportedSubalgebra' P (hS hm)⟩,
      ⟨m, hm, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [hF, ← hy]
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single]

/-- The inverse image of the ideal sheaf of a monomial ideal along a toric morphism is the ideal
sheaf of the monomial ideal of the image of the generators under `ψ = φ^*`. -/
private theorem comap_toricMorphism_ofIdealTop_aux {k : Type u} [Field k] {M M' N N' : Type}
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ} (φ : N →ₗ[ℤ] N') (ψ : M' →ₗ[ℤ] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (hσ : Set.MapsTo (φ.baseChange ℝ) σ σ') (S : Set M')
    (hS : S ⊆ (toricMonoid ℝ p' σ' : Set M')) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.map
        (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p' σ')))).inv.hom
        (monomialIdeal k (toricMonoid ℝ p' σ') S))).comap (toricMorphism k ℝ φ ψ hφψ hσ) =
    Scheme.IdealSheafData.ofIdealTop (Ideal.map
        (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p σ)))).inv.hom
        (monomialIdeal k (toricMonoid ℝ p σ) (ψ '' S))) := by
  obtain ⟨F, hF, hFx⟩ : ∃ F : CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p' σ')) ⟶
      CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p σ)),
      toricMorphism k ℝ φ ψ hφψ hσ = Spec.map F ∧
        ∀ x, ((F.hom x : supportedSubalgebra k (toricMonoid ℝ p σ)) : AddMonoidAlgebra k M) =
          AddMonoidAlgebra.mapDomain ψ (x : AddMonoidAlgebra k M') :=
    ⟨_, rfl, fun x => rfl⟩
  rw [hF, comap_ofIdealTop_aux, Ideal.map_map]
  congr 1
  have hnat : (Spec.map F).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p' σ')))).inv.hom =
      (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ p σ)))).inv.hom.comp
        F.hom := by
    ext x
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality F) x).symm
  rw [hnat, ← Ideal.map_map,
    map_monomialIdeal_of_mapDomain_aux (toricMonoid ℝ p' σ') (toricMonoid ℝ p σ) ψ F.hom hFx S hS]

/-- The set `ι^*A = {∑_j a_{e(j)} e_j^* : a ∈ A}` of characters of `ℤ^n`. -/
private abbrev iotaSet {ι : Type*} (n : ℕ) (e : Fin n → ι) (A : Finset (ι → ℕ)) :
    Set (Module.Dual ℤ (Fin n → ℤ)) :=
  (fun a : ι → ℕ ↦ ∑ j : Fin n, (a (e j) : ℤ) • (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)) ''
    (A : Set (ι → ℕ))

/-- Normalized blow-ups along two ideals of `W` which agree after inverse image along smooth
morphisms to the two bases are the two base changes of the normalized blow-ups. -/
private theorem exists_iso_aux {X' W Y : Scheme.{u}} (IX : X'.IdealSheafData) (g : W ⟶ X')
    [Smooth g] (J : Y.IdealSheafData) (h : W ⟶ Y) [Smooth h]
    (hIX : ∀ U : (blowUp IX).Opens, IsCompact (U : Set (blowUp IX)) →
      (irreducibleComponents U).Finite)
    (hJ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (heq : J.comap h = IX.comap g) :
    ∃ e : pullback (normalizedBlowUp J hJ) h ≅ pullback (normalizedBlowUp IX hIX) g,
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have hflat := MMP.Resolution.isPullback_canonicalLift_blowUpToBase_of_flat IX g
  haveI : Smooth (MMP.Resolution.canonicalLift g IX) :=
    MorphismProperty.of_isPullback (P := @Smooth) hflat.flip inferInstance
  have hK := finite_irreducibleComponents_of_smooth (MMP.Resolution.canonicalLift g IX) hIX
  obtain ⟨φ₁, h₁⟩ := exists_isPullback_normalizedBlowUp_comap_of_smooth IX g hIX hK
  have h₂' : ∃ φ₂ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (IX.comap g)) hK ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
      IsPullback φ₂ (normalizedBlowUp (IX.comap g) hK) (normalizedBlowUp J hJ) h := by
    have : ∀ (K : W.IdealSheafData)
        (hK' : ∀ U : (blowUp K).Opens, IsCompact (U : Set (blowUp K)) →
          (irreducibleComponents U).Finite), K = J.comap h →
        ∃ φ₂ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp K) hK' ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
        IsPullback φ₂ (normalizedBlowUp K hK') (normalizedBlowUp J hJ) h := by
      intro K hK' hKJ
      subst hKJ
      exact exists_isPullback_normalizedBlowUp_comap_of_smooth J h hJ hK'
    exact this _ hK heq.symm
  obtain ⟨φ₂, h₂⟩ := h₂'
  refine ⟨h₂.isoPullback.symm ≪≫ h₁.isoPullback, ?_⟩
  rw [Iso.trans_hom, Category.assoc, h₁.isoPullback_hom_snd, Iso.symm_hom, Iso.inv_comp_eq]
  exact h₂.isoPullback_hom_snd.symm

/-- If `q⁻¹M = z'⁻¹J_T` and `τ⁻¹J_T = J`, and `z'`, `τ` agree on the fibre product, then the
inverse images of `M` and `J` to the fibre product agree. -/
private theorem comap_eq_aux₂ {B V Ps Xs T : Scheme.{u}} (M : B.IdealSheafData) (q : V ⟶ B)
    (JT : T.IdealSheafData) (J : Xs.IdealSheafData) (τ : Xs ⟶ T) (z' : V ⟶ T) (fs : Ps ⟶ Xs)
    (ss : Ps ⟶ V) (hsq : ss ≫ z' = fs ≫ τ) (hJ : JT.comap τ = J) (hq : M.comap q = JT.comap z') :
    J.comap fs = (M.comap q).comap ss := by
  rw [hq, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, hJ]

/-- The inverse image ideals along `p ≫ pr_X` and `c ≫ pr_{X_σ}` agree as soon as they agree on
`X_σ ×_{𝔸^n} V` after pulling back `M.comap q` along the second projection. -/
private theorem comap_eq_aux {X B V W Xs Ps : Scheme.{u}} (M : B.IdealSheafData) (f : X ⟶ B)
    (q : V ⟶ B) (p : W ⟶ pullback f q) (cc : W ⟶ Ps) (fs : Ps ⟶ Xs) (ss : Ps ⟶ V)
    (hcs : cc ≫ ss = p ≫ pullback.snd f q) (J : Xs.IdealSheafData)
    (hP : J.comap fs = (M.comap q).comap ss) :
    J.comap (cc ≫ fs) = (M.comap f).comap (p ≫ pullback.fst f q) := by
  have e0 : (M.comap f).comap (pullback.fst f q) = (M.comap q).comap (pullback.snd f q) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  rw [Scheme.IdealSheafData.comap_comp J cc fs, hP, ← Scheme.IdealSheafData.comap_comp, hcs,
    Scheme.IdealSheafData.comap_comp (M.comap q) p, Scheme.IdealSheafData.comap_comp (M.comap f) p,
    e0]

/-- **The modification of the source over a toroidal chart.** Let `c` be a toroidal chart of
`f : X ⟶ B` with respect to `(D_X, D_B)`, `A ⊆ ℕ^{D_B.support}` finite, `π_X : X_A ⟶ X` the
normalized blow-up of `f⁻¹𝓘_A · 𝒪_X`, and `π : (X_σ)_{I_{φ^*ι^*A}} ⟶ X_σ` the normalized blow-up
of the monomial ideal of `φ^*ι^*A`, where `ι^*a = ∑_j a_{i(j)} e_j^*`. Then the fibre products
`(X_σ)_{I_{φ^*ι^*A}} ×_{X_σ} W` (along `h = pr_{X_σ} ∘ c`) and `X_A ×_X W` (along
`g = pr_X ∘ p`) are isomorphic over `W`. -/
@[mmp "lem_tsr_ak_upstairs_chart_ideal_base_change"]
public theorem ToroidalChart.exists_iso_pullback_normalizedBlowUp_monomialIdeal
    {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : X ⟶ B} {DX : Divisor X} {x : X} (c : ToroidalChart sB DB f DX x)
    (A : Finset (DB.support → ℕ))
    (hIX : ∀ U : (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)).Opens,
      IsCompact (U : Set (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f))) →
      (irreducibleComponents U).Finite)
    (hIσ : letI := c.addCommGroup
      ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv.hom
          (monomialIdeal k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)))
            (c.φ.dualMap '' ((fun a : DB.support → ℕ ↦ ∑ j : Fin c.n,
              (a ⟨(c.i j).1, (c.i j).2.1⟩ : ℤ) • (LinearMap.proj j : (Fin c.n → ℤ) →ₗ[ℤ] ℤ)) ''
              (A : Set (DB.support → ℕ)))))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    letI := c.addCommGroup
    ∃ e : pullback (normalizedBlowUp _ hIσ) (c.c ≫ pullback.fst _ _) ≅
        pullback (normalizedBlowUp _ hIX) (c.p ≫ pullback.fst f c.q),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  classical
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  have hc := c.isSNCChart
  haveI := hc.isAffine
  haveI := hc.etale
  haveI := c.etale_p
  haveI := c.etale_c
  haveI : IsIso (thetaOrth k (Fin c.n)) := isIso_thetaOrth k (Fin c.n)
  haveI hzs : Smooth (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦
      c.z j.down) := hc.smooth
  let z' : c.V ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
      (orthantSet (Fin c.n)) :=
    AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) ≫
      inv (thetaOrth k (Fin c.n))
  have hz : z' ≫ thetaOrth k (Fin c.n) =
      AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) := by
    simp [z']
  have hcoord : ∀ (j : Fin c.n) h, z'.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
      (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
        (orthantSet (Fin c.n)))))).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, h⟩) =
        c.z j := by
    intro j h
    have h1 := congrArg (fun F => F.appTop.hom (AffineSpace.coord (Spec (.of k)) (ULift.up j))) hz
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, thetaOrth,
      AffineSpace.homOfVector_appTop_coord] at h1
    exact h1
  have hSsub : iotaSet c.n (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support)) A ⊆
      (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
      (orthantSet (Fin c.n)) : Set (Module.Dual ℤ (Fin c.n → ℤ))) := by
    rintro _ ⟨a, -, rfl⟩
    show _ ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
      (orthantSet (Fin c.n))
    rw [mem_orthantMonoid_iff']
    intro l
    simp [Pi.single_apply]
  have hq : (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap c.q =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.map
      (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
        (orthantSet (Fin c.n)))))).inv.hom
      (monomialIdeal k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
        (orthantSet (Fin c.n)))
        (iotaSet c.n (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support)) A)))).comap
        z' := by
    rw [hc.comap_monomialIdealSheaf A, comap_ofIdealTop_aux, Ideal.map_map]
    exact congrArg Scheme.IdealSheafData.ofIdealTop
      (map_monomialIdeal_aux (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support))
        c.z _ hcoord A).symm
  have hJ := comap_toricMorphism_ofIdealTop_aux (k := k)
    (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)))
    c.φ c.φ.dualMap (fun _ _ => rfl) c.mapsTo
    (iotaSet c.n (fun j : Fin c.n => (⟨(c.i j).1, (c.i j).2.1⟩ : DB.support)) A) hSsub
  have hsnd : ∀ {Z : Scheme.{u}} (t : Z ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))
      (s : Z ⟶ c.V), t ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ
        c.φ.dualMap (fun _ _ => rfl) c.mapsTo ≫ thetaOrth k (Fin c.n) =
      s ≫ AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) →
      s ≫ z' = t ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ
        c.φ.dualMap (fun _ _ => rfl) c.mapsTo := by
    intro Z t s hts
    simp only [z', ← Category.assoc, ← hts]
    simp
  refine exists_iso_aux _ (c.p ≫ pullback.fst f c.q) _ (c.c ≫ pullback.fst _ _) hIX hIσ
    (comap_eq_aux _ f c.q c.p c.c (pullback.fst _ _) (pullback.snd _ _) c.c_snd _
      (comap_eq_aux₂ _ c.q _ _ _ z' _ _ (hsnd _ _ pullback.condition) hJ hq))

end MMP
