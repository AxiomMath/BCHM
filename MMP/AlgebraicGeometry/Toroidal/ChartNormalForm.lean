module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toric.Smooth.PolynomialLocalization
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.Chart.EtaleNormal
public import MMP.AlgebraicGeometry.ReducedInducedSubscheme
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularStalk
public import MMP.AlgebraicGeometry.Toroidal.UnitTwistSmooth
public import MMP.AlgebraicGeometry.Toric.TorusIsogenyEtale
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Morphisms.Etale.OverField
public import MMP.AlgebraicGeometry.IdealSheafSubscheme

/-!
# Normal form of toroidal charts

Let `f : X → B` be a morphism from a normal variety to a smooth variety `B` with a reduced snc
divisor `D_B`, let `D_X` be a divisor on `X` and `x ∈ X` a closed point. Let `u₁, …, u_n` be a
basis of `ℤ^n` with dual basis `u₁*, …, u_n*`, let `r ≤ n`, let `τ'` be the smooth cone generated
by `u₁, …, u_r` and let `s_l = χ^{u_l*}` on `X_{τ'} ≅ 𝔸^r × 𝔾_m^{n-r}`. Suppose given

1. an étale morphism `Q : V'' → B` from a variety, a smooth morphism `y : V'' → X_{τ'}` and a
   closed point `v₀` with `s_l(y(v₀)) = 0` for `l ≤ r`, together with distinct components
   `D_{i_1}, …, D_{i_r}` of `D_B` through `Q(v₀)` such that `Q⁻¹(D_{i_l}) = V(s_l ∘ y)` and
   `Q⁻¹(D_B) = V(∏_{l ≤ r} s_l ∘ y)` as closed subsets;
2. a lattice `N`, a cone `σ ⊆ N_ℝ` and `φ : N → ℤ^n` with `φ_ℝ(σ) ⊆ τ'` and `φ ⊗ ℚ` surjective;
3. a variety `W''` with an étale `P : W'' → X ×_B V''`, a closed point `w''` over `(x, v₀)`, and
   an étale morphism `C : W'' → X_σ ×_{X_{τ'}} V''` of `V''`-schemes with
   `(pr_X ∘ P)⁻¹(D_X) = C⁻¹(∂X_σ ×_{X_{τ'}} V'')`.

Then `f` has a toroidal chart at `x` with respect to `(D_X, D_B)` whose lattice is
`N₁ = {m ∈ N : ⟨u_l*, φ(m)⟩ = 0 for r < l}`, whose cone is `σ`, regarded in `(N₁)_ℝ`, whose
homomorphism is `φ₁ : N₁ → ℤ^r`, `m ↦ (⟨u_l*, φ(m)⟩)_{l ≤ r}`, and whose labelling is `l ↦ i_l`.

## Main results

* `exists_toroidalChart_of_smoothCone_pullback`: an étale chart of `B` pulled back from the smooth
  cone `τ'`, a lattice map `φ : N → ℤ^n` carrying `σ` into `τ'`, and an étale chart of `X ×_B V''`
  by `X_σ ×_{X_{τ'}} V''` together give a toroidal chart of `f` at `x` with lattice `N₁`, cone `σ`,
  homomorphism `φ₁` and labelling `l ↦ i_l`.

## Implementation notes

* A toroidal chart is data (`ToroidalChart`), and prescribing its lattice, cone, homomorphism and
  labelling would be an equation between dependently typed fields. The conclusion lists the fields
  of the chart instead: an snc chart (`IsSNCChart`) with the prescribed labelling, the lattice `N₁`
  (a submodule of `N`), a cone `σ₁ ⊆ (N₁)_ℝ` whose image in `N_ℝ` under the real extension of the
  inclusion `N₁ ⊆ N` is `σ`, the homomorphism `φ₁`, and the remaining data of `ToroidalChart` with
  its conditions. The chart itself is then assembled by the anonymous constructor of
  `ToroidalChart`.
* `N₁`, `φ₁`, `τ'` and the sections `s_l` are arguments characterised by hypotheses, which keeps
  the statement readable; each is determined by its hypothesis. The dual basis is that of
  `Module.Basis.dualBasis`, and `⟨u_l*, φ(m)⟩` is its `l`-th element evaluated at `φ m`. The
  indices `l ≤ r` are `Fin r`, embedded in `Fin n` by `Fin.castLE`. Every `u_l*` lies in
  `P_{τ'}`, so `s_l` is defined for all `l`; only `l ≤ r` enter the hypotheses.
* The labelling is a map into the components of `D_B` through `f(x)`, as in `IsSNCChart`; since
  `P(w'')` lies over `x` and over `v₀`, `f(x) = Q(v₀)`, so this is the condition `Q(v₀) ∈ D_{i_l}`.
* `y` is a morphism of `k`-schemes: its composite with the structure morphism of
  `X_{τ'} = Spec k[P_{τ'}]` is that of `V''`.
* The divisor `D_X` enters only through its support, and its reducedness is not needed; it is
  omitted. The base field is an algebraically closed field of characteristic zero in place
  of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace ChartNF

section Toric

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N]

/-- The dual monoid `P_σ`. -/
private noncomputable abbrev PM (σ : Set (ℝ ⊗[ℤ] N)) : AddSubmonoid (Module.Dual ℤ N) :=
  toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

/-- The affine toric variety. -/
private noncomputable abbrev TV (σ : Set (ℝ ⊗[ℤ] N)) : Scheme.{u} :=
  affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

variable {k}

private lemma single_mem_supp {σ : Set (ℝ ⊗[ℤ] N)} {m : Module.Dual ℤ N} (hm : m ∈ PM σ) :
    AddMonoidAlgebra.of' k (Module.Dual ℤ N) m ∈ supportedSubalgebra k (PM σ) := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

/-- The character `χ^m`. -/
private noncomputable def chi (k : Type u) [Field k] {σ : Set (ℝ ⊗[ℤ] N)} (m : Module.Dual ℤ N)
    (hm : m ∈ PM σ) : supportedSubalgebra k (PM σ) :=
  ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) m, single_mem_supp hm⟩

/-- The function `χ^m` pulled back along `g`. -/
private noncomputable def ev {k : Type u} [Field k] {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) : Γ(S, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv (chi k m hm))

private lemma ev_comp {k : Type u} [Field k] {S S' : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (h : S' ⟶ S) (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) :
    ev (h ≫ g) m hm = h.appTop (ev g m hm) := by
  unfold ev
  rw [Scheme.Hom.comp_appTop]
  rfl

private lemma chi_mul {σ : Set (ℝ ⊗[ℤ] N)} (m m' : Module.Dual ℤ N) (hm : m ∈ PM σ)
    (hm' : m' ∈ PM σ) :
    chi k (σ := σ) (m + m') ((PM σ).add_mem hm hm') = chi k m hm * chi k m' hm' := by
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma chi_zero {σ : Set (ℝ ⊗[ℤ] N)} :
    chi k (σ := σ) 0 (PM σ).zero_mem = 1 := by
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]
  rfl

private lemma ev_add {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g : S ⟶ TV k σ)
    (m m' : Module.Dual ℤ N) (hm : m ∈ PM σ) (hm' : m' ∈ PM σ) :
    ev g (m + m') ((PM σ).add_mem hm hm') = ev g m hm * ev g m' hm' := by
  simp [ev, chi_mul m m' hm hm']

private lemma ev_zero {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g : S ⟶ TV k σ) :
    ev g 0 (PM σ).zero_mem = 1 := by
  simp [ev, chi_zero]

private lemma appTop_specMap_inv' {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  exact (congrArg (fun F => F.hom x) this).symm

private lemma dualMap_mem_PM {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {m' : Module.Dual ℤ N'} (hm' : m' ∈ PM σ') : φ.dualMap m' ∈ PM σ := by
  intro u hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
    (1 ⊗ₜ φ.dualMap m')
  have key : ∀ u : ℝ ⊗[ℤ] N, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u (1 ⊗ₜ φ.dualMap m') =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N').flip
        (φ.baseChange ℝ u) (1 ⊗ₜ m') := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [key]
  exact hm' (h hu)

private lemma ev_toricMorphism {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {S : Scheme.{u}} (g : S ⟶ TV k σ) (m' : Module.Dual ℤ N') (hm' : m' ∈ PM σ') :
    ev (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
      (fun _ _ => rfl) h) m' hm' = ev g (φ.dualMap m') (dualMap_mem_PM φ h hm') := by
  rw [ev_comp]
  unfold ev
  congr 1
  unfold toricMorphism
  rw [appTop_specMap_inv']
  congr 1
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]

private lemma ev_congr {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g : S ⟶ TV k σ)
    {m m' : Module.Dual ℤ N} (h : m = m') (hm : m ∈ PM σ) (hm' : m' ∈ PM σ) :
    ev g m hm = ev g m' hm' := by
  subst h; rfl

/-- The structure morphism `X_σ ⟶ Spec k`. -/
private noncomputable abbrev strT (k : Type u) [Field k] (σ : Set (ℝ ⊗[ℤ] N)) :
    TV k σ ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (PM σ))))

private lemma hom_ext_ev {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g g' : S ⟶ TV k σ)
    (hk : g ≫ strT k σ = g' ≫ strT k σ)
    (h : ∀ m hm, ev g m hm = ev g' m hm) : g = g' := by
  classical
  apply ext_of_isAffine
  let A := supportedSubalgebra k (PM σ)
  let f : A →+* Γ(S, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom
  let f' : A →+* Γ(S, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ g'.appTop).hom
  have n := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
  have e1 : ∀ (g : S ⟶ TV k σ) (c : k),
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom (algebraMap k A c) =
        (g ≫ strT k σ).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    intro g c
    rw [Scheme.Hom.comp_appTop]
    show g.appTop ((Scheme.ΓSpecIso (.of A)).inv (algebraMap k A c)) =
      g.appTop ((strT k σ).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    congr 1
    exact congrArg (fun F => F.hom c) n
  have hkk : ∀ c : k, f (algebraMap k A c) = f' (algebraMap k A c) := by
    intro c
    show ((Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop).hom (algebraMap k A c) =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ g'.appTop).hom (algebraMap k A c)
    rw [e1, e1, hk]
  have hff : f = f' := by
    refine RingHom.ext fun x => ?_
    obtain ⟨y, hy⟩ := x
    have hy' : y ∈ Submodule.span k ((fun m => (AddMonoidAlgebra.single m 1 :
        AddMonoidAlgebra k (Module.Dual ℤ N))) '' ((PM σ : AddSubmonoid _) : Set _)) := by
      rw [← AddMonoidAlgebra.supported_eq_span_single]; exact hy
    have hsub : ∀ z, z ∈ Submodule.span k ((fun m => (AddMonoidAlgebra.single m 1 :
        AddMonoidAlgebra k (Module.Dual ℤ N))) '' ((PM σ : AddSubmonoid _) : Set _)) → z ∈ A := by
      intro z hz
      rw [← AddMonoidAlgebra.supported_eq_span_single] at hz
      exact hz
    refine Submodule.span_induction
      (p := fun z hz => f ⟨z, hsub z hz⟩ = f' ⟨z, hsub z hz⟩) ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨m, hm, rfl⟩
      exact h m hm
    · exact (map_zero f).trans (map_zero f').symm
    · intro x y hx hy hfx hfy
      have e : (⟨x + y, hsub _ (Submodule.add_mem _ hx hy)⟩ : A) =
          ⟨x, hsub _ hx⟩ + ⟨y, hsub _ hy⟩ := rfl
      rw [e, map_add, map_add, hfx, hfy]
    · intro c x hx hfx
      have e : (⟨c • x, hsub _ (Submodule.smul_mem _ c hx)⟩ : A) =
          algebraMap k A c * ⟨x, hsub _ hx⟩ := by
        apply Subtype.ext
        simp [Algebra.smul_def]
      rw [e, map_mul, map_mul, hfx, hkk]
  have h1 : (Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ g'.appTop := CommRingCat.hom_ext hff
  exact (cancel_epi _).1 h1

section Lift

variable {M : Type} [AddCommGroup M] (P : AddSubmonoid M)

private lemma single_mem_P {m : M} (hm : m ∈ P) :
    AddMonoidAlgebra.of' k M m ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

private lemma mapDomain_mem' (x : AddMonoidAlgebra k P) :
    AddMonoidAlgebra.mapDomainAlgHom k k P.subtype x ∈ supportedSubalgebra k P := by
  classical
  show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
  rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  intro m hm
  have := Finsupp.mapDomain_support (f := P.subtype) (s := x.coeff) (Finset.mem_coe.1 hm)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 this
  exact a.2

/-- The monoid algebra of `P` maps into `k[P] ⊆ k[M]`. -/
private noncomputable def toSupp' : AddMonoidAlgebra k P →ₐ[k] supportedSubalgebra k P :=
  (AddMonoidAlgebra.mapDomainAlgHom k k P.subtype).codRestrict _ (mapDomain_mem' P)

private lemma toSupp'_bijective : Function.Bijective (toSupp' (k := k) P) := by
  classical
  constructor
  · intro x y h
    have h' := congrArg Subtype.val h
    exact AddMonoidAlgebra.mapDomain_injective P.subtype_injective h'
  · intro y
    have hy : (y : AddMonoidAlgebra k M) ∈ AddMonoidAlgebra.supported k k (P : Set M) := y.2
    rw [AddMonoidAlgebra.mem_supported] at hy
    refine ⟨AddMonoidAlgebra.comapDomain P.subtype P.subtype_injective
      (y : AddMonoidAlgebra k M), ?_⟩
    apply Subtype.ext
    show AddMonoidAlgebra.mapDomain P.subtype _ = _
    exact AddMonoidAlgebra.mapDomain_comapDomain (by
      intro m hm
      exact ⟨⟨m, hy hm⟩, rfl⟩) P.subtype_injective

private lemma toSupp'_single (m : P) :
    ((toSupp' P (AddMonoidAlgebra.single m (1 : k)) : supportedSubalgebra k P) :
      AddMonoidAlgebra k M) = AddMonoidAlgebra.single (m : M) 1 := by
  show AddMonoidAlgebra.mapDomain _ _ = _
  exact AddMonoidAlgebra.mapDomain_single

/-- Ring homomorphisms out of `k[P]` from monoid homomorphisms. -/
private lemma exists_ringHom_supp {R : Type*} [CommRing R] (κ : k →+* R)
    (μ : Multiplicative P →* R) :
    ∃ f : supportedSubalgebra k P →+* R, (∀ c : k, f (algebraMap k _ c) = κ c) ∧
      ∀ (m : M) (hm : m ∈ P), f ⟨AddMonoidAlgebra.of' k M m, single_mem_P P hm⟩ =
        μ (Multiplicative.ofAdd ⟨m, hm⟩) := by
  classical
  letI : Algebra k R := κ.toAlgebra
  let Λ : AddMonoidAlgebra k P →ₐ[k] R := AddMonoidAlgebra.lift k R P μ
  let e := AlgEquiv.ofBijective (toSupp' (k := k) P) (toSupp'_bijective P)
  refine ⟨(Λ.comp e.symm.toAlgHom).toRingHom, ?_, ?_⟩
  · intro c
    show (Λ.comp e.symm.toAlgHom) (algebraMap k _ c) = κ c
    rw [AlgHom.commutes]; rfl
  · intro m hm
    have h1 : (⟨AddMonoidAlgebra.of' k M m, single_mem_P P hm⟩ : supportedSubalgebra k P) =
        e (AddMonoidAlgebra.single ⟨m, hm⟩ 1) :=
      Subtype.ext (by
        show _ = ((toSupp' (k := k) P (AddMonoidAlgebra.single ⟨m, hm⟩ 1) :
          supportedSubalgebra k P) : AddMonoidAlgebra k M)
        rw [toSupp'_single]; rfl)
    show (Λ.comp e.symm.toAlgHom) _ = _
    rw [h1]
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom,
      AlgEquiv.symm_apply_apply]
    simp [Λ, AddMonoidAlgebra.lift_single]

end Lift

private lemma appTop_toSpecΓ_specMap_inv {A : CommRingCat.{u}} {S : Scheme.{u}}
    (f : A ⟶ Γ(S, ⊤)) (x : A) :
    (S.toSpecΓ ≫ Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x) = f x := by
  rw [Scheme.Hom.comp_appTop]
  show S.toSpecΓ.appTop ((Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x)) = _
  rw [appTop_specMap_inv', Scheme.toSpecΓ_appTop]
  simp

/-- The structure ring map `k → Γ(S, ⊤)`. -/
private noncomputable def ringOfStr {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) : k →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom

private lemma exists_hom_of_monoidHom {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (s : S ⟶ Spec (.of k)) (μ : Multiplicative (PM σ) →* Γ(S, ⊤)) :
    ∃ g : S ⟶ TV k σ, g ≫ strT k σ = s ∧
      ∀ m hm, ev g m hm = μ (Multiplicative.ofAdd ⟨m, hm⟩) := by
  obtain ⟨f, hf1, hf2⟩ := exists_ringHom_supp (k := k) (PM σ) (ringOfStr s) μ
  let A := supportedSubalgebra k (PM σ)
  refine ⟨S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f), ?_, ?_⟩
  · apply ext_of_isAffine
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨c, rfl⟩ : ∃ c : k, (Scheme.ΓSpecIso (.of k)).inv c = x :=
      ⟨(Scheme.ΓSpecIso (.of k)).hom x, by simp⟩
    rw [Scheme.Hom.comp_appTop]
    show (S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)).appTop
      ((strT k σ).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
        s.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    rw [strT, appTop_specMap_inv', appTop_toSpecΓ_specMap_inv]
    exact hf1 c
  · intro m hm
    unfold ev
    rw [appTop_toSpecΓ_specMap_inv]
    exact hf2 m hm

end Toric

section Split

variable {N : Type} [AddCommGroup N] {N₂ : Type} [AddCommGroup N₂]

/-- A splitting `N = N₁ ⊕ N₂` of lattices. -/
private structure Split (N₁ : Submodule ℤ N) (N₂ : Type) [AddCommGroup N₂] where
  ι₂ : N₂ →ₗ[ℤ] N
  pr₂ : N →ₗ[ℤ] N₂
  pr₁ : N →ₗ[ℤ] N₁
  pr₂_ι₂ : pr₂ ∘ₗ ι₂ = LinearMap.id
  pr₂_ι₁ : pr₂ ∘ₗ N₁.subtype = 0
  pr₁_ι₂ : pr₁ ∘ₗ ι₂ = 0
  pr₁_ι₁ : pr₁ ∘ₗ N₁.subtype = LinearMap.id
  sum : N₁.subtype ∘ₗ pr₁ + ι₂ ∘ₗ pr₂ = LinearMap.id

variable {N₁ : Submodule ℤ N} (sp : Split N₁ N₂)

private lemma Split.apply_sum (m : Module.Dual ℤ N) :
    m = (m.comp N₁.subtype).comp sp.pr₁ + (m.comp sp.ι₂).comp sp.pr₂ := by
  ext x
  have := LinearMap.congr_fun sp.sum x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.id_apply] at this
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [← map_add, this]

private lemma mem_PM_zero {N' : Type} [AddCommGroup N'] (m : Module.Dual ℤ N') :
    m ∈ PM ({0} : Set (ℝ ⊗[ℤ] N')) := by
  intro u hu
  rw [Set.mem_singleton_iff.1 hu]
  simp

private lemma toricMorphism_str {N' : Type} [AddCommGroup N'] (k : Type u) [Field k]
    (φ : N →ₗ[ℤ] N') {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (h : Set.MapsTo (φ.baseChange ℝ) σ σ') :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h ≫
      strT k σ' = strT k σ := by
  have : ∃ g : supportedSubalgebra k (PM σ') →ₐ[k] supportedSubalgebra k (PM σ),
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h =
        Spec.map (CommRingCat.ofHom g.toRingHom) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := this
  rw [hg]
  unfold strT
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact g.commutes a

variable {k : Type u} [Field k] {σ : Set (ℝ ⊗[ℤ] N)} {σ₁ : Set (ℝ ⊗[ℤ] N₁)}
  (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) σ σ₁)
  (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))

/-- The projection `X_σ ⟶ X_{σ₁}`. -/
private noncomputable def Split.π₁ : TV k σ ⟶ TV k σ₁ :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) sp.pr₁ sp.pr₁.dualMap
    (fun _ _ => rfl) hp₁

/-- The projection `X_σ ⟶ T_{N₂}`. -/
private noncomputable def Split.π₂ : TV k σ ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] N₂)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) sp.pr₂ sp.pr₂.dualMap
    (fun _ _ => rfl) hp₂

private lemma Split.π₁_str : Split.π₁ (k := k) sp hp₁ ≫ strT k σ₁ = strT k σ :=
  toricMorphism_str k _ hp₁

private lemma Split.π₂_str :
    Split.π₂ (k := k) sp hp₂ ≫ strT k ({0} : Set (ℝ ⊗[ℤ] N₂)) = strT k σ :=
  toricMorphism_str k _ hp₂

private lemma Split.mem_PM₁ (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    {m : Module.Dual ℤ N} (hm : m ∈ PM σ) : m.comp N₁.subtype ∈ PM σ₁ :=
  dualMap_mem_PM N₁.subtype h₁ hm

private lemma Split.ev_π₁ {S : Scheme.{u}} (g : S ⟶ TV k σ) (m₁ : Module.Dual ℤ N₁)
    (hm₁ : m₁ ∈ PM σ₁) :
    ev (g ≫ Split.π₁ sp hp₁) m₁ hm₁ =
      ev g (sp.pr₁.dualMap m₁) (dualMap_mem_PM sp.pr₁ hp₁ hm₁) :=
  ev_toricMorphism sp.pr₁ hp₁ g m₁ hm₁

private lemma Split.ev_π₂ {S : Scheme.{u}} (g : S ⟶ TV k σ) (m₂ : Module.Dual ℤ N₂)
    (hm₂ : m₂ ∈ PM ({0} : Set (ℝ ⊗[ℤ] N₂))) :
    ev (g ≫ Split.π₂ sp hp₂) m₂ hm₂ =
      ev g (sp.pr₂.dualMap m₂) (dualMap_mem_PM sp.pr₂ hp₂ hm₂) :=
  ev_toricMorphism sp.pr₂ hp₂ g m₂ hm₂

private lemma Split.ev_split (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ) {S : Scheme.{u}}
    (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) :
    ev g m hm = ev (g ≫ Split.π₁ sp hp₁) (m.comp N₁.subtype) (Split.mem_PM₁ h₁ hm) *
      ev (g ≫ Split.π₂ sp hp₂) (m.comp sp.ι₂) (mem_PM_zero _) := by
  rw [Split.ev_π₁, Split.ev_π₂, ← ev_add]
  exact ev_congr g (sp.apply_sum m) _ _

private lemma Split.comp_pr₁_ι₁ (m₁ : Module.Dual ℤ N₁) :
    (sp.pr₁.dualMap m₁).comp N₁.subtype = m₁ := by
  ext x
  have := LinearMap.congr_fun sp.pr₁_ι₁ x
  simpa using congrArg m₁ this

private lemma Split.comp_pr₁_ι₂ (m₁ : Module.Dual ℤ N₁) :
    (sp.pr₁.dualMap m₁).comp sp.ι₂ = 0 := by
  ext x
  have := LinearMap.congr_fun sp.pr₁_ι₂ x
  simpa using congrArg m₁ this

private lemma Split.comp_pr₂_ι₁ (m₂ : Module.Dual ℤ N₂) :
    (sp.pr₂.dualMap m₂).comp N₁.subtype = 0 := by
  ext x
  have := LinearMap.congr_fun sp.pr₂_ι₁ x
  simpa using congrArg m₂ this

private lemma Split.comp_pr₂_ι₂ (m₂ : Module.Dual ℤ N₂) :
    (sp.pr₂.dualMap m₂).comp sp.ι₂ = m₂ := by
  ext x
  have := LinearMap.congr_fun sp.pr₂_ι₂ x
  simpa using congrArg m₂ this

private lemma Split.exists_lift (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (g₁ : S ⟶ TV k σ₁) (g₂ : S ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hg₁ : g₁ ≫ strT k σ₁ = s) (hg₂ : g₂ ≫ strT k ({0} : Set (ℝ ⊗[ℤ] N₂)) = s) :
    ∃ g : S ⟶ TV k σ, g ≫ Split.π₁ sp hp₁ = g₁ ∧ g ≫ Split.π₂ sp hp₂ = g₂ ∧
      g ≫ strT k σ = s := by
  let μ : Multiplicative (PM σ) →* Γ(S, ⊤) :=
    { toFun := fun a =>
        ev g₁ ((Multiplicative.toAdd a).1.comp N₁.subtype)
          (Split.mem_PM₁ h₁ (Multiplicative.toAdd a).2) *
        ev g₂ ((Multiplicative.toAdd a).1.comp sp.ι₂) (mem_PM_zero _)
      map_one' := by
        show ev g₁ _ _ * ev g₂ _ _ = 1
        rw [ev_congr g₁ (m' := 0) (by simp) _ (PM σ₁).zero_mem,
          ev_congr g₂ (m' := 0) (by simp) _ (PM _).zero_mem, ev_zero, ev_zero, one_mul]
      map_mul' := by
        intro a b
        show ev g₁ _ _ * ev g₂ _ _ = (ev g₁ _ _ * ev g₂ _ _) * (ev g₁ _ _ * ev g₂ _ _)
        rw [ev_congr g₁ (m' := (Multiplicative.toAdd a).1.comp N₁.subtype +
            (Multiplicative.toAdd b).1.comp N₁.subtype) (by simp [LinearMap.add_comp]) _
            ((PM σ₁).add_mem (Split.mem_PM₁ h₁ (Multiplicative.toAdd a).2)
              (Split.mem_PM₁ h₁ (Multiplicative.toAdd b).2)),
          ev_congr g₂ (m' := (Multiplicative.toAdd a).1.comp sp.ι₂ +
            (Multiplicative.toAdd b).1.comp sp.ι₂) (by simp [LinearMap.add_comp]) _
            ((PM _).add_mem (mem_PM_zero _) (mem_PM_zero _)),
          ev_add, ev_add]
        · ring
        all_goals first | exact mem_PM_zero _ | exact Split.mem_PM₁ h₁ (SetLike.coe_mem _) }
  obtain ⟨g, hg, hμ⟩ := exists_hom_of_monoidHom s μ
  have hμ' : ∀ m hm, ev g m hm = ev g₁ (m.comp N₁.subtype) (Split.mem_PM₁ h₁ hm) *
      ev g₂ (m.comp sp.ι₂) (mem_PM_zero _) := fun m hm => hμ m hm
  have e1 : g ≫ Split.π₁ sp hp₁ = g₁ := by
    apply hom_ext_ev
    · rw [Category.assoc, Split.π₁_str, hg, hg₁]
    · intro m₁ hm₁
      rw [Split.ev_π₁, hμ', ev_congr g₁ (Split.comp_pr₁_ι₁ sp m₁) _ hm₁,
        ev_congr g₂ (Split.comp_pr₁_ι₂ sp m₁) _ (PM _).zero_mem, ev_zero, mul_one]
  have e2 : g ≫ Split.π₂ sp hp₂ = g₂ := by
    apply hom_ext_ev
    · rw [Category.assoc, Split.π₂_str, hg, hg₂]
    · intro m₂ hm₂
      rw [Split.ev_π₂, hμ', ev_congr g₁ (Split.comp_pr₂_ι₁ sp m₂) _ (PM σ₁).zero_mem,
        ev_congr g₂ (Split.comp_pr₂_ι₂ sp m₂) _ hm₂, ev_zero, one_mul]
  exact ⟨g, e1, e2, hg⟩

private lemma Split.hom_ext_prod (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    {S : Scheme.{u}}
    (g g' : S ⟶ TV k σ) (hk : g ≫ strT k σ = g' ≫ strT k σ)
    (e1 : g ≫ Split.π₁ sp hp₁ = g' ≫ Split.π₁ sp hp₁)
    (e2 : g ≫ Split.π₂ sp hp₂ = g' ≫ Split.π₂ sp hp₂) : g = g' := by
  apply hom_ext_ev _ _ hk
  intro m hm
  rw [Split.ev_split sp hp₁ hp₂ h₁ g m hm, Split.ev_split sp hp₁ hp₂ h₁ g' m hm, e1, e2]

end Split

/-! ### Lattice data -/

section Lattice

private theorem exists_nsmul_mem_range_of_surjective_baseChange {A : Type*} [AddCommGroup A]
    {J : Type*} [Fintype J] [DecidableEq J]
    (f : A →ₗ[ℤ] (J → ℤ)) (hf : Function.Surjective (f.baseChange ℚ)) (b : J → ℤ) :
    ∃ d : ℕ, d ≠ 0 ∧ d • b ∈ LinearMap.range f := by
  obtain ⟨x, hx⟩ := hf ((1 : ℚ) ⊗ₜ[ℤ] b)
  have key : ∀ x : ℚ ⊗[ℤ] A, ∃ (d : ℕ) (a : A), d ≠ 0 ∧ x = ((d : ℚ)⁻¹) ⊗ₜ[ℤ] a := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul q a =>
      refine ⟨q.den, q.num • a, q.den_nz, ?_⟩
      rw [TensorProduct.tmul_smul]
      congr 1
      rw [zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den]
    | add x y hx hy =>
      obtain ⟨d₁, a₁, h₁, rfl⟩ := hx
      obtain ⟨d₂, a₂, h₂, rfl⟩ := hy
      refine ⟨d₁ * d₂, (d₂ : ℤ) • a₁ + (d₁ : ℤ) • a₂, mul_ne_zero h₁ h₂, ?_⟩
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      have e1 : ((d₂ : ℤ) • (((d₁ * d₂ : ℕ) : ℚ)⁻¹)) = (d₁ : ℚ)⁻¹ := by
        have : (d₁ : ℚ) ≠ 0 := by exact_mod_cast h₁
        have : (d₂ : ℚ) ≠ 0 := by exact_mod_cast h₂
        rw [zsmul_eq_mul]; push_cast; field_simp
      have e2 : ((d₁ : ℤ) • (((d₁ * d₂ : ℕ) : ℚ)⁻¹)) = (d₂ : ℚ)⁻¹ := by
        have : (d₁ : ℚ) ≠ 0 := by exact_mod_cast h₁
        have : (d₂ : ℚ) ≠ 0 := by exact_mod_cast h₂
        rw [zsmul_eq_mul]; push_cast; field_simp
      congr 2 <;> [exact e1.symm; exact e2.symm]
  obtain ⟨d, a, hd, rfl⟩ := key x
  refine ⟨d, hd, a, ?_⟩
  have h2 : ((d : ℚ)⁻¹) ⊗ₜ[ℤ] f a = (1 : ℚ) ⊗ₜ[ℤ] b := by
    simpa using hx
  funext j
  have := congrArg (fun t => ((Pi.basisFun ℤ J).baseChange ℚ).repr t j) h2
  simp [Module.Basis.baseChange_repr_tmul] at this
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h3 : ((f a j : ℤ) : ℚ) = (d : ℚ) * (b j : ℚ) := by
    field_simp at this
    linarith
  have h4 : f a j = d * b j := by exact_mod_cast h3
  simpa using h4

private theorem exists_lattice_split {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N]
    {J : Type} [Fintype J] [DecidableEq J]
    (ψ : N →ₗ[ℤ] (J → ℤ)) (hψ : Function.Surjective (ψ.baseChange ℚ)) :
    ∃ (N₂ : Type) (_ : AddCommGroup N₂) (_ : Module.Free ℤ N₂) (_ : Module.Finite ℤ N₂)
      (φ₂ : N₂ →ₗ[ℤ] (J → ℤ)) (ι₂ : N₂ →ₗ[ℤ] N) (pr₂ : N →ₗ[ℤ] N₂)
      (pr₁ : N →ₗ[ℤ] LinearMap.ker ψ),
      Function.Injective φ₂ ∧ (LinearMap.range φ₂).toAddSubgroup.index ≠ 0 ∧
      φ₂ ∘ₗ pr₂ = ψ ∧ pr₂ ∘ₗ ι₂ = LinearMap.id ∧ pr₂ ∘ₗ (LinearMap.ker ψ).subtype = 0 ∧
      pr₁ ∘ₗ ι₂ = 0 ∧ pr₁ ∘ₗ (LinearMap.ker ψ).subtype = LinearMap.id ∧
      (LinearMap.ker ψ).subtype ∘ₗ pr₁ + ι₂ ∘ₗ pr₂ = LinearMap.id := by
  classical
  let L : Submodule ℤ (J → ℤ) := LinearMap.range ψ
  let ψL : N →ₗ[ℤ] L := ψ.rangeRestrict
  have hψL : Function.Surjective ψL := LinearMap.surjective_rangeRestrict ψ
  obtain ⟨ι₂, hι₂⟩ := Module.projective_lifting_property ψL LinearMap.id hψL
  have hψι : ∀ x, ψ (ι₂ x) = (x : J → ℤ) := fun x => by
    have := LinearMap.congr_fun hι₂ x
    exact congrArg Subtype.val this
  have hmem : ∀ m, ψ (m - ι₂ (ψL m)) = 0 := fun m => by
    rw [map_sub, hψι]; simp [ψL]
  let pr₁ : N →ₗ[ℤ] LinearMap.ker ψ :=
    LinearMap.codRestrict (LinearMap.ker ψ) (LinearMap.id - ι₂ ∘ₗ ψL) (fun m => hmem m)
  have hpr : ∀ m, (pr₁ m : N) = m - ι₂ (ψL m) := fun m => rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, L.subtype, ι₂, ψL, pr₁,
    Subtype.val_injective, ?_, ?_, hι₂, ?_, ?_, ?_, ?_⟩
  · have hH : ∀ b : J → ℤ, ∃ d : ℕ, d ≠ 0 ∧
        d • b ∈ (LinearMap.range L.subtype).toAddSubgroup := by
      intro b
      obtain ⟨d, hd, hb⟩ := exists_nsmul_mem_range_of_surjective_baseChange ψ hψ b
      exact ⟨d, hd, by simpa [L] using hb⟩
    have : AddGroup.FG ((J → ℤ) ⧸ (LinearMap.range L.subtype).toAddSubgroup) :=
      AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective _)
    have : Finite ((J → ℤ) ⧸ (LinearMap.range L.subtype).toAddSubgroup) := by
      refine AddCommGroup.finite_of_fg_torsion _ ?_
      intro q
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨d, hd, hb⟩ := hH b
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨d, Nat.pos_of_ne_zero hd, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hb
    exact AddSubgroup.index_ne_zero_of_finite
  · ext m; simp [ψL]
  · refine LinearMap.ext fun m => Subtype.ext ?_
    have : ψ m = 0 := m.2
    simpa [ψL] using this
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have h1 : ψL (ι₂ x) = x := LinearMap.congr_fun hι₂ x
    simp only [LinearMap.comp_apply, hpr, h1, LinearMap.id_apply, sub_self, LinearMap.zero_apply,
      Submodule.coe_zero]
  · refine LinearMap.ext fun m => Subtype.ext ?_
    have : ψ m = 0 := m.2
    have h2 : ψL m = 0 := Subtype.ext (by simpa [ψL] using this)
    simp only [LinearMap.comp_apply, hpr, Submodule.subtype_apply, h2, map_zero, sub_zero,
      LinearMap.id_apply]
  · refine LinearMap.ext fun m => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, hpr,
      sub_add_cancel, LinearMap.id_apply]

private theorem exists_split_data {n r : ℕ} (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (φ : N →ₗ[ℤ] (Fin n → ℤ)) (hφ : Function.Surjective (φ.baseChange ℚ))
    (N₁ : Submodule ℤ N)
    (hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin n, r ≤ (l : ℕ) → u.dualBasis l (φ m) = 0) :
    ∃ (N₂ : Type) (_ : AddCommGroup N₂) (_ : Module.Free ℤ N₂) (_ : Module.Finite ℤ N₂)
      (sp : Split N₁ N₂) (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)),
      Function.Injective φ₂ ∧ (LinearMap.range φ₂).toAddSubgroup.index ≠ 0 ∧
      (∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m)) := by
  classical
  let J := {l : Fin n // r ≤ (l : ℕ)}
  let Pr : (Fin n → ℤ) →ₗ[ℤ] (J → ℤ) := LinearMap.pi fun j => u.dualBasis j.1
  let ψ : N →ₗ[ℤ] (J → ℤ) := Pr ∘ₗ φ
  have hPr : Function.Surjective Pr := by
    intro b
    refine ⟨∑ j : J, b j • u j.1, ?_⟩
    funext j'
    simp only [Pr, map_sum, map_smul, LinearMap.pi_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · simp [Module.Basis.dualBasis_apply_self]
    · intro j _ hj
      have : j'.1 ≠ j.1 := fun h => hj (Subtype.ext h.symm)
      simp [Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, this.symm]
    · simp
  have hψ : Function.Surjective (ψ.baseChange ℚ) := by
    have : ψ.baseChange ℚ = Pr.baseChange ℚ ∘ₗ φ.baseChange ℚ := LinearMap.baseChange_comp _ _
    rw [this]
    exact (LinearMap.lTensor_surjective ℚ hPr).comp hφ
  have hker : N₁ = LinearMap.ker ψ := by
    ext m
    rw [hN₁, LinearMap.mem_ker]
    constructor
    · intro h; funext j; exact h j.1 j.2
    · intro h l hl; exact congrFun h ⟨l, hl⟩
  obtain ⟨N₂, i1, i2, i3, φ₂, ι₂, pr₂, pr₁, hinj, hidx, h1, h2, h3, h4, h5, h6⟩ :=
    exists_lattice_split ψ hψ
  subst hker
  exact ⟨N₂, i1, i2, i3, ⟨ι₂, pr₂, pr₁, h2, h3, h4, h5, h6⟩, φ₂, hinj, hidx,
    fun m => by
      funext j
      exact congrFun (LinearMap.congr_fun h1 m) j⟩

end Lattice

/-! ### Cone data -/

section ConeData

variable {N : Type} [AddCommGroup N] {N₁ : Submodule ℤ N} {N₂ : Type} [AddCommGroup N₂]
  (sp : Split N₁ N₂)

private lemma Split.baseChange_sum (v : ℝ ⊗[ℤ] N) :
    N₁.subtype.baseChange ℝ (sp.pr₁.baseChange ℝ v) + sp.ι₂.baseChange ℝ (sp.pr₂.baseChange ℝ v) =
      v := by
  have := congrArg (fun f : N →ₗ[ℤ] N => f.baseChange ℝ v) sp.sum
  simpa [LinearMap.baseChange_add, LinearMap.baseChange_comp] using this

private lemma Split.baseChange_pr₁_ι₁ (x : ℝ ⊗[ℤ] N₁) :
    sp.pr₁.baseChange ℝ (N₁.subtype.baseChange ℝ x) = x := by
  have := congrArg (fun f : N₁ →ₗ[ℤ] N₁ => f.baseChange ℝ x) sp.pr₁_ι₁
  simpa [LinearMap.baseChange_comp] using this

private lemma Split.baseChange_pr₂_ι₁ (x : ℝ ⊗[ℤ] N₁) :
    sp.pr₂.baseChange ℝ (N₁.subtype.baseChange ℝ x) = 0 := by
  have := congrArg (fun f : N₁ →ₗ[ℤ] N₂ => f.baseChange ℝ x) sp.pr₂_ι₁
  simpa [LinearMap.baseChange_comp] using this

private lemma Split.eq_of_pr₂_eq_zero {v : ℝ ⊗[ℤ] N} (h : sp.pr₂.baseChange ℝ v = 0) :
    N₁.subtype.baseChange ℝ (sp.pr₁.baseChange ℝ v) = v := by
  have := sp.baseChange_sum v
  rwa [h, map_zero, add_zero] at this

private lemma Split.pr₂_eq_zero_of {J : Type*} [AddCommGroup J] (φ₂ : N₂ →ₗ[ℤ] J)
    (hφ₂ : Function.Injective φ₂) (ψ : N →ₗ[ℤ] J) (hrel : φ₂ ∘ₗ sp.pr₂ = ψ)
    {v : ℝ ⊗[ℤ] N} (h : ψ.baseChange ℝ v = 0) : sp.pr₂.baseChange ℝ v = 0 := by
  have hinj : Function.Injective (φ₂.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap φ₂ hφ₂
  apply hinj
  rw [map_zero, ← h, ← hrel, LinearMap.baseChange_comp]
  rfl

include sp in
private lemma Split.injective_baseChange_ι₁ : Function.Injective (N₁.subtype.baseChange ℝ) := by
  intro x y h
  have := congrArg (sp.pr₁.baseChange ℝ) h
  rwa [sp.baseChange_pr₁_ι₁, sp.baseChange_pr₁_ι₁] at this

private theorem Split.exists_cone {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (h0 : ∀ v ∈ σ, sp.pr₂.baseChange ℝ v = 0) :
    ∃ σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁),
      σ₁ = σ.map (sp.pr₁.baseChange ℝ) ∧ σ₁.map (N₁.subtype.baseChange ℝ) = σ ∧
      PointedCone.IsRationalPolyhedral σ₁ ∧ (σ₁ : ConvexCone ℝ (ℝ ⊗[ℤ] N₁)).Salient := by
  classical
  have hmap : (σ.map (sp.pr₁.baseChange ℝ)).map (N₁.subtype.baseChange ℝ) = σ := by
    ext v
    simp only [PointedCone.map, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      show (N₁.subtype.baseChange ℝ) ((sp.pr₁.baseChange ℝ) x) ∈ σ
      rw [sp.eq_of_pr₂_eq_zero (h0 x hx)]; exact hx
    · intro hv
      exact ⟨_, ⟨v, hv, rfl⟩, sp.eq_of_pr₂_eq_zero (h0 v hv)⟩
  refine ⟨σ.map (sp.pr₁.baseChange ℝ), rfl, hmap, ?_, ?_⟩
  · obtain ⟨S, rfl⟩ := hσ
    refine ⟨S.image sp.pr₁, ?_⟩
    simp [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image,
      LinearMap.baseChange_tmul]
  · intro x hx hx0 hnx
    have hx' : N₁.subtype.baseChange ℝ x ∈ σ := by
      rw [← hmap]; exact ⟨x, hx, rfl⟩
    have hnx' : -(N₁.subtype.baseChange ℝ x) ∈ σ := by
      rw [← hmap, ← map_neg]; exact ⟨-x, hnx, rfl⟩
    refine hσs _ hx' (fun h => hx0 (Split.injective_baseChange_ι₁ sp (by simpa using h))) hnx'

end ConeData

/-! ### Numerical facts on `τ'` -/

section Orth

variable {n : ℕ} (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ)

/-- The cone `τ'` as a set. -/
private noncomputable abbrev tauSet : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}) : Set _)

private lemma pair_baseChange {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B)
    (v : ℝ ⊗[ℤ] A) (m : Module.Dual ℤ B) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ B →ₗ[ℤ] Module.Dual ℤ B).flip
      (f.baseChange ℝ v) (1 ⊗ₜ m) =
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ A →ₗ[ℤ] Module.Dual ℤ A).flip v
      (1 ⊗ₜ f.dualMap m) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma dualBasis_mem_PM_hull (S : Set (Fin n)) (l : Fin n) :
    u.dualBasis l ∈ PM ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' S) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
  classical
  show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
  rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
  simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
  intro j _
  split_ifs <;> simp

private lemma dualBasis_mem_PM (l : Fin n) : u.dualBasis l ∈ PM (tauSet u r) :=
  dualBasis_mem_PM_hull u {l : Fin n | (l : ℕ) < r} l

private theorem ringHom_ext_tau {k : Type u} [Field k] (s : Finset (Fin n))
    {σ : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (hσ : σ = ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' (s : Set (Fin n))) :
      _root_.PointedCone ℝ _) : Set _))
    {R : Type*} [CommRing R]
    (f f' : supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ]
      Module.Dual ℤ (Fin n → ℤ)) σ) →+* R)
    (hk : ∀ c : k, f (algebraMap k _ c) = f' (algebraMap k _ c))
    (hm : ∀ i, AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis i) ∈
      supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ]
        Module.Dual ℤ (Fin n → ℤ)) σ))
    (hx : ∀ (l : Fin n),
      f ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), hm l⟩ =
      f' ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), hm l⟩) :
    f = f' := by
  subst hσ
  have key := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ) u s
  let g : Fin n → supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
          ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' (s : Set (Fin n))) :
            _root_.PointedCone ℝ _) : Set _)) := fun i =>
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis i), hm i⟩
  letI : Algebra (MvPolynomial (Fin n) k) (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' (s : Set (Fin n))) :
        _root_.PointedCone ℝ _) : Set _))) :=
    (MvPolynomial.aeval (R := k) g).toRingHom.toAlgebra
  have key' : IsLocalization.Away (∏ i ∈ sᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) k))
      (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' (s : Set (Fin n))) :
          _root_.PointedCone ℝ _) : Set _))) := key
  refine IsLocalization.ringHom_ext (Submonoid.powers
    (∏ i ∈ sᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) k))) (j := f) (k := f') ?_
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro c
    exact (congrArg f (MvPolynomial.aeval_C _ c)).trans
      ((hk c).trans (congrArg f' (MvPolynomial.aeval_C _ c)).symm)
  · intro i
    exact (congrArg f (MvPolynomial.aeval_X g i)).trans
      ((hx i).trans (congrArg f' (MvPolynomial.aeval_X g i)).symm)

private lemma hom_ext_of_ringHom {k : Type u} [Field k] {S : Scheme.{u}}
    {σ : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (g g' : S ⟶ TV k σ)
    (h : ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv ≫ g.appTop).hom =
      ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv ≫ g'.appTop).hom) :
    g = g' := by
  apply ext_of_isAffine
  exact (cancel_epi _).1 (CommRingCat.hom_ext h)

private lemma ringHom_algebraMap_eq {k : Type u} [Field k] {S : Scheme.{u}}
    {σ : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (g g' : S ⟶ TV k σ) (hk : g ≫ strT k σ = g' ≫ strT k σ) (c : k) :
    ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv ≫ g.appTop).hom
        (algebraMap k (supportedSubalgebra k (PM σ)) c) =
      ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv ≫ g'.appTop).hom
        (algebraMap k (supportedSubalgebra k (PM σ)) c) := by
  have n := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (PM σ))))
  have e1 : ∀ (g : S ⟶ TV k σ),
      ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv ≫ g.appTop).hom
        (algebraMap k (supportedSubalgebra k (PM σ)) c) =
        (g ≫ strT k σ).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    intro g
    rw [Scheme.Hom.comp_appTop]
    show g.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv
        (algebraMap k (supportedSubalgebra k (PM σ)) c)) =
      g.appTop ((strT k σ).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    congr 1
    exact congrArg (fun F => F.hom c) n
  rw [e1, e1, hk]

private lemma hom_ext_tau {k : Type u} [Field k] {S : Scheme.{u}} (g g' : S ⟶ TV k (tauSet u r))
    (hk : g ≫ strT k (tauSet u r) = g' ≫ strT k (tauSet u r))
    (h : ∀ l, ev g (u.dualBasis l) (dualBasis_mem_PM u r l) =
      ev g' (u.dualBasis l) (dualBasis_mem_PM u r l)) : g = g' := by
  apply hom_ext_of_ringHom
  refine ringHom_ext_tau u (Finset.univ.filter fun l : Fin n => (l : ℕ) < r) ?_ _ _
    (ringHom_algebraMap_eq g g' hk) (fun i => single_mem_P _ (dualBasis_mem_PM u r i)) ?_
  · ext l; simp [tauSet]
  · intro l
    exact h l

private lemma pairing_dualBasis_nonneg {v : ℝ ⊗[ℤ] (Fin n → ℤ)} (hv : v ∈ tauSet u r)
    (l : Fin n) :
    0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip v
      (1 ⊗ₜ u.dualBasis l) :=
  dualBasis_mem_PM u r l hv

private lemma Pr_baseChange_zero {r : ℕ} {v : ℝ ⊗[ℤ] (Fin n → ℤ)} (hv : v ∈ tauSet u r) :
    (LinearMap.pi fun j : {l : Fin n // r ≤ (l : ℕ)} => u.dualBasis j.1 :
      (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)).baseChange ℝ v = 0 := by
  classical
  have hv' : v ∈ Submodule.span _ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}) :=
    hv
  refine Submodule.span_induction
    (p := fun v _ => (LinearMap.pi fun j : {l : Fin n // r ≤ (l : ℕ)} => u.dualBasis j.1 :
      (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)).baseChange ℝ v = 0) ?_ ?_ ?_ ?_ hv'
  · rintro _ ⟨l', hl', rfl⟩
    have : ∀ j : {l : Fin n // r ≤ (l : ℕ)}, u.dualBasis j.1 (u l') = 0 := by
      intro j
      have : j.1 ≠ l' := fun h => by
        have := j.2; rw [h] at this; exact absurd hl' (not_lt.2 this)
      simp [Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, this]
    have h0 : (LinearMap.pi fun j : {l : Fin n // r ≤ (l : ℕ)} => u.dualBasis j.1 :
        (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)) (u l') = 0 := by
      funext j; exact this j
    rw [LinearMap.baseChange_tmul, h0, TensorProduct.tmul_zero]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · rintro ⟨c, hc⟩ y _ hy
    show (LinearMap.pi fun j : {l : Fin n // r ≤ (l : ℕ)} => u.dualBasis j.1 :
      (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)).baseChange ℝ (c • y) = 0
    rw [map_smul, hy, smul_zero]

private lemma mapsTo_orthant_σ₁ {r : ℕ} (hr : r ≤ n) {N : Type} [AddCommGroup N]
    {N₁ : Submodule ℤ N}
    (φ : N →ₗ[ℤ] (Fin n → ℤ)) (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m))
    {σ : Set (ℝ ⊗[ℤ] N)} (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    {σ₁ : Set (ℝ ⊗[ℤ] N₁)} (h : ∀ x ∈ σ₁, N₁.subtype.baseChange ℝ x ∈ σ) :
    Set.MapsTo (φ₁.baseChange ℝ) σ₁
      {v | ∀ j : Fin r, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).flip v
        (1 ⊗ₜ LinearMap.proj j)} := by
  intro x hx j
  have h1 := pairing_dualBasis_nonneg u r (hφσ (h x hx)) (Fin.castLE hr j)
  rw [pair_baseChange φ, pair_baseChange N₁.subtype] at h1
  show 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).flip
    (φ₁.baseChange ℝ x) (1 ⊗ₜ LinearMap.proj j)
  rw [pair_baseChange φ₁]
  convert h1 using 3
  ext m
  simp [hφ₁]

/-- The orthant `ℝ^r_{≥0}`. -/
private def orthantSet (r : ℕ) : Set (ℝ ⊗[ℤ] (Fin r → ℤ)) :=
  {v | ∀ j : Fin r, 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).flip v
    (1 ⊗ₜ LinearMap.proj j)}

private lemma proj_mem_PM_orthant {r : ℕ} (j : Fin r) :
    (LinearMap.proj j : Module.Dual ℤ (Fin r → ℤ)) ∈ PM (orthantSet r) := fun _ hv => hv j

/-- The toric morphism `X_{σ₁} ⟶ 𝔸^r`. -/
private noncomputable def Phi1 {k : Type u} [Field k] {r : ℕ} {N₁ : Type} [AddCommGroup N₁]
    {σ₁ : Set (ℝ ⊗[ℤ] N₁)} (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
    (hmaps : Set.MapsTo (φ₁.baseChange ℝ) σ₁ (orthantSet r)) :
    TV k σ₁ ⟶ 𝔸(ULift.{u} (Fin r); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ₁ φ₁.dualMap (fun _ _ => rfl)
      hmaps ≫
    AffineSpace.homOfVector (strT k (orthantSet r))
      (fun j : ULift.{u} (Fin r) =>
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM (orthantSet r))))).inv
          (chi k (LinearMap.proj j.down) (proj_mem_PM_orthant j.down)))

private lemma coord_Phi1 {k : Type u} [Field k] {r : ℕ} {N₁ : Type} [AddCommGroup N₁]
    {σ₁ : Set (ℝ ⊗[ℤ] N₁)} (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
    (hmaps : Set.MapsTo (φ₁.baseChange ℝ) σ₁ (orthantSet r)) {S : Scheme.{u}} (g : S ⟶ TV k σ₁)
    (j : Fin r) :
    (g ≫ Phi1 φ₁ hmaps).appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)) =
      ev g (φ₁.dualMap (LinearMap.proj j))
        (dualMap_mem_PM φ₁ hmaps (proj_mem_PM_orthant j)) := by
  rw [← ev_toricMorphism φ₁ hmaps g (LinearMap.proj j) (proj_mem_PM_orthant j)]
  have e : g ≫ Phi1 φ₁ hmaps = (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ₁
      φ₁.dualMap (fun _ _ => rfl) hmaps) ≫
      AffineSpace.homOfVector (strT k (orthantSet r))
      (fun j : ULift.{u} (Fin r) =>
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM (orthantSet r))))).inv
          (chi k (LinearMap.proj j.down) (proj_mem_PM_orthant j.down))) :=
    (Category.assoc _ _ _).symm
  rw [e, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
  rfl

section Twist

variable {k : Type u} [Field k] {r : ℕ} (hr : r ≤ n) {N : Type} [AddCommGroup N]
  {N₁ : Submodule ℤ N} {N₂ : Type} [AddCommGroup N₂] (sp : Split N₁ N₂)
  (φ : N →ₗ[ℤ] (Fin n → ℤ)) (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
  {σ : Set (ℝ ⊗[ℤ] N)} {σ₁ : Set (ℝ ⊗[ℤ] N₁)}

/-- The toric morphism `Φ : X_σ ⟶ X_{τ'}`. -/
private noncomputable abbrev XΦ (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r)) :
    TV k σ ⟶ TV k (tauSet u r) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ

/-- The restriction `γ_j` of `φ^* u_j^*` to `N₂`. -/
private noncomputable def gam (j : Fin r) : Module.Dual ℤ N₂ :=
  ((u.dualBasis (Fin.castLE hr j)).comp φ).comp sp.ι₂

private lemma ev_XΦ_split (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) σ σ₁)
    (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (hφ₁σ : Set.MapsTo (φ₁.baseChange ℝ) σ₁ (orthantSet r))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m)) {S : Scheme.{u}}
    (g : S ⟶ TV k σ) (j : Fin r) :
    ev (g ≫ XΦ u φ hφσ) (u.dualBasis (Fin.castLE hr j)) (dualBasis_mem_PM u r _) =
      ev (g ≫ Split.π₁ sp hp₁) (φ₁.dualMap (LinearMap.proj j))
          (dualMap_mem_PM φ₁ hφ₁σ (proj_mem_PM_orthant j)) *
        ev (g ≫ Split.π₂ sp hp₂) (gam u hr sp φ j) (mem_PM_zero _) := by
  unfold XΦ
  rw [ev_toricMorphism φ hφσ g _ (dualBasis_mem_PM u r _),
    Split.ev_split sp hp₁ hp₂ h₁ g]
  congr 1
  · refine ev_congr _ ?_ _ _
    ext x
    simp [hφ₁]

private lemma ev_XΦ_split₂ (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) σ σ₁)
    (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin n, r ≤ (l : ℕ) → u.dualBasis l (φ m) = 0)
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))
    (hrel : ∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m)) {S : Scheme.{u}}
    (g : S ⟶ TV k σ) (l : Fin n) (hl : r ≤ (l : ℕ)) :
    ev (g ≫ XΦ u φ hφσ) (u.dualBasis l) (dualBasis_mem_PM u r _) =
      ev (g ≫ Split.π₂ sp hp₂) (φ₂.dualMap (LinearMap.proj ⟨l, hl⟩)) (mem_PM_zero _) := by
  unfold XΦ
  rw [ev_toricMorphism φ hφσ g _ (dualBasis_mem_PM u r _),
    Split.ev_split sp hp₁ hp₂ h₁ g]
  have e1 : (φ.dualMap (u.dualBasis l)).comp N₁.subtype = 0 := by
    ext x
    exact (hN₁ x.1).1 x.2 l hl
  rw [ev_congr _ e1 _ (PM σ₁).zero_mem, ev_zero, one_mul]
  refine ev_congr _ ?_ _ _
  ext x
  have := congrFun (hrel (sp.ι₂ x)) ⟨l, hl⟩
  have e2 := LinearMap.congr_fun sp.pr₂_ι₂ x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e2
  rw [e2] at this
  simpa using this.symm

private lemma Phi1_over {N₁' : Type} [AddCommGroup N₁'] {σ₁' : Set (ℝ ⊗[ℤ] N₁')}
    (φ₁' : N₁' →ₗ[ℤ] (Fin r → ℤ)) (hmaps : Set.MapsTo (φ₁'.baseChange ℝ) σ₁' (orthantSet r)) :
    Phi1 (k := k) φ₁' hmaps ≫ (𝔸(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k)) =
      strT k σ₁' := by
  have e : Phi1 (k := k) φ₁' hmaps = toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
      φ₁' φ₁'.dualMap (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector (strT k (orthantSet r))
      (fun j : ULift.{u} (Fin r) =>
        (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM (orthantSet r))))).inv
          (chi k (LinearMap.proj j.down) (proj_mem_PM_orthant j.down))) := rfl
  rw [e, Category.assoc, AffineSpace.homOfVector_over, toricMorphism_str]

private lemma twist_iff (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) σ σ₁)
    (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (hφ₁σ : Set.MapsTo (φ₁.baseChange ℝ) σ₁ (orthantSet r))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m))
    (hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin n, r ≤ (l : ℕ) → u.dualBasis l (φ m) = 0)
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))
    (hrel : ∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m))
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) (y₃ : V ⟶ TV k (tauSet u r))
    (t : V ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] N₂))) (ε : Fin r → Γ(V, ⊤))
    (hε : ∀ j, ε j * ev t (gam u hr sp φ j) (mem_PM_zero _) = 1)
    (hyt : ∀ (l : Fin n) (hl : r ≤ (l : ℕ)), ev y₃ (u.dualBasis l) (dualBasis_mem_PM u r l) =
      ev t (φ₂.dualMap (LinearMap.proj ⟨l, hl⟩)) (mem_PM_zero _))
    (hy₃ : y₃ ≫ strT k (tauSet u r) = sV) {S : Scheme.{u}} (g : S ⟶ TV k σ) (v : S ⟶ V)
    (hgt : g ≫ Split.π₂ sp hp₂ = v ≫ t) (hgs : g ≫ strT k σ = v ≫ sV) :
    g ≫ XΦ u φ hφσ = v ≫ y₃ ↔
      (g ≫ Split.π₁ sp hp₁) ≫ Phi1 φ₁ hφ₁σ =
        v ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin r) =>
          ε j.down * ev y₃ (u.dualBasis (Fin.castLE hr j.down)) (dualBasis_mem_PM u r _)) := by
  have hcoordV : ∀ j : Fin r, (v ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin r) =>
      ε j.down * ev y₃ (u.dualBasis (Fin.castLE hr j.down)) (dualBasis_mem_PM u r _))).appTop
        (AffineSpace.coord (Spec (.of k)) (ULift.up j)) =
      v.appTop (ε j * ev y₃ (u.dualBasis (Fin.castLE hr j)) (dualBasis_mem_PM u r _)) := by
    intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
  have hγ : ∀ j : Fin r, ev (g ≫ Split.π₂ sp hp₂) (gam u hr sp φ j) (mem_PM_zero _) =
      v.appTop (ev t (gam u hr sp φ j) (mem_PM_zero _)) := by
    intro j
    rw [hgt, ev_comp]
  have hε' : ∀ j, v.appTop (ε j) * v.appTop (ev t (gam u hr sp φ j) (mem_PM_zero _)) = 1 := by
    intro j
    rw [← map_mul, hε, map_one]
  have hXΦs : XΦ (k := k) u φ hφσ ≫ strT k (tauSet u r) = strT k σ :=
    toricMorphism_str k φ hφσ
  constructor
  · intro h
    apply AffineSpace.hom_ext
    · rw [Category.assoc, Phi1_over, Category.assoc, Split.π₁_str, hgs, Category.assoc,
        AffineSpace.homOfVector_over]
    · rintro ⟨j⟩
      rw [coord_Phi1, hcoordV]
      have h1 : ev (g ≫ XΦ u φ hφσ) (u.dualBasis (Fin.castLE hr j)) (dualBasis_mem_PM u r _) =
          ev (v ≫ y₃) (u.dualBasis (Fin.castLE hr j)) (dualBasis_mem_PM u r _) := by rw [h]
      rw [ev_XΦ_split u hr sp φ φ₁ h₁ hp₁ hp₂ hφσ hφ₁σ hφ₁ g j, hγ j, ev_comp v y₃] at h1
      rw [map_mul]
      linear_combination (v.appTop (ε j)) * h1 -
        (ev (g ≫ Split.π₁ sp hp₁) (φ₁.dualMap (LinearMap.proj j))
          (dualMap_mem_PM φ₁ hφ₁σ (proj_mem_PM_orthant j))) * hε' j
  · intro h
    apply hom_ext_tau
    · rw [Category.assoc, hXΦs, hgs, Category.assoc, hy₃]
    · intro l
      by_cases hl : (l : ℕ) < r
      · obtain ⟨j, rfl⟩ : ∃ j : Fin r, Fin.castLE hr j = l := ⟨⟨l, hl⟩, rfl⟩
        have h2 : ev (g ≫ Split.π₁ sp hp₁) (φ₁.dualMap (LinearMap.proj j))
            (dualMap_mem_PM φ₁ hφ₁σ (proj_mem_PM_orthant j)) =
            v.appTop (ε j * ev y₃ (u.dualBasis (Fin.castLE hr j)) (dualBasis_mem_PM u r _)) := by
          have := congrArg (fun F => F.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j))) h
          dsimp only at this
          rwa [coord_Phi1, hcoordV] at this
        rw [ev_XΦ_split u hr sp φ φ₁ h₁ hp₁ hp₂ hφσ hφ₁σ hφ₁ g j, hγ j, ev_comp v y₃, h2,
          map_mul]
        linear_combination (v.appTop (ev y₃ (u.dualBasis (Fin.castLE hr j))
          (dualBasis_mem_PM u r _))) * hε' j
      · have hl' : r ≤ (l : ℕ) := not_lt.1 hl
        rw [ev_XΦ_split₂ u sp φ h₁ hp₁ hp₂ hφσ hN₁ φ₂ hrel g l hl', hgt, ev_comp v t,
          ev_comp v y₃, hyt l hl']

end Twist

private lemma surjective_φ₁ {r : ℕ} (hr : r ≤ n) {N : Type} [AddCommGroup N]
    {N₁ : Submodule ℤ N}
    {N₂ : Type} [AddCommGroup N₂] (sp : Split N₁ N₂)
    (φ : N →ₗ[ℤ] (Fin n → ℤ)) (hφ : Function.Surjective (φ.baseChange ℚ))
    (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m))
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)) (hinj : Function.Injective φ₂)
    (hrel : ∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m)) :
    Function.Surjective (φ₁.baseChange ℚ) := by
  classical
  let Pr : (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ) :=
    LinearMap.pi fun j => u.dualBasis j.1
  let Pr' : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.pi fun l => u.dualBasis (Fin.castLE hr l)
  let ι' : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    (Pi.basisFun ℤ (Fin r)).constr ℤ (fun l => u (Fin.castLE hr l))
  have hι' : ∀ l, ι' (Pi.single l 1) = u (Fin.castLE hr l) := fun l => by
    have := (Pi.basisFun ℤ (Fin r)).constr_basis ℤ (fun l => u (Fin.castLE hr l)) l
    rwa [Pi.basisFun_apply] at this
  have hPr'ι' : Pr' ∘ₗ ι' = LinearMap.id := by
    apply (Pi.basisFun ℤ (Fin r)).ext
    intro l
    funext l'
    simp [Pr', hι', Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Pi.single_apply, Fin.castLE_inj]
    exact if_congr eq_comm rfl rfl
  have hPrι' : Pr ∘ₗ ι' = 0 := by
    apply (Pi.basisFun ℤ (Fin r)).ext
    intro l
    funext j
    have : j.1 ≠ Fin.castLE hr l := fun h => by
      have := j.2; rw [h] at this; exact absurd this (not_le.2 l.2)
    simp [Pr, hι', Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_apply,
      this]
  have hφ₁eq : φ₁ = Pr' ∘ₗ φ ∘ₗ N₁.subtype := by
    ext m l; simp [Pr', hφ₁]
  have hrel' : φ₂ ∘ₗ sp.pr₂ = Pr ∘ₗ φ := by
    ext m j; exact congrFun (hrel m) j
  intro a
  obtain ⟨n₀, hn₀⟩ := hφ (ι'.baseChange ℚ a)
  have h2 : sp.pr₂.baseChange ℚ n₀ = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap φ₂ hinj
    have e1 : φ₂.baseChange ℚ (sp.pr₂.baseChange ℚ n₀) = (Pr ∘ₗ φ).baseChange ℚ n₀ := by
      rw [← hrel', LinearMap.baseChange_comp]; rfl
    have e2 : (Pr ∘ₗ φ).baseChange ℚ n₀ = 0 := by
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hn₀, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hPrι']
      simp
    exact (e1.trans e2).trans (map_zero _).symm
  have h3 : N₁.subtype.baseChange ℚ (sp.pr₁.baseChange ℚ n₀) = n₀ := by
    have := congrArg (fun f : N →ₗ[ℤ] N => f.baseChange ℚ n₀) sp.sum
    simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.baseChange_id, LinearMap.id_apply, h2, map_zero,
      add_zero] at this
    exact this
  refine ⟨sp.pr₁.baseChange ℚ n₀, ?_⟩
  rw [hφ₁eq, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, h3, hn₀, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hPr'ι']
  simp

end Orth

/-! ### The open immersion of the twisted fibre product -/

/-- The twisted fibre product `Z` embeds as the open subscheme `{π₂ = t}` of `Y'`. -/
private theorem exists_isOpenImmersion_twist
    {S₀ Xσ X₁ T G Tτ A V : Scheme.{u}}
    (sXσ : Xσ ⟶ S₀) (sX₁ : X₁ ⟶ S₀) (sT : T ⟶ S₀) (sA : A ⟶ S₀) (sV : V ⟶ S₀)
    (sTτ : Tτ ⟶ S₀)
    (Φ : Xσ ⟶ Tτ) (π₁ : Xσ ⟶ X₁) (π₂ : Xσ ⟶ T) (Θ : T ⟶ G) (κ : Tτ ⟶ G) (Φ₁ : X₁ ⟶ A)
    (y₃ : V ⟶ Tτ) (t : V ⟶ T) (z : V ⟶ A) [Etale Θ]
    (hΦκ : Φ ≫ κ = π₂ ≫ Θ) (ht : t ≫ Θ = y₃ ≫ κ)
    (hπ₁ : π₁ ≫ sX₁ = sXσ) (hΦ₁ : Φ₁ ≫ sA = sX₁) (hz : z ≫ sA = sV) (htV : t ≫ sT = sV)
    (hΦs : Φ ≫ sTτ = sXσ) (hy₃ : y₃ ≫ sTτ = sV)
    (lift : ∀ {S : Scheme.{u}} (s : S ⟶ S₀) (g₁ : S ⟶ X₁) (g₂ : S ⟶ T), g₁ ≫ sX₁ = s →
      g₂ ≫ sT = s → ∃ g : S ⟶ Xσ, g ≫ π₁ = g₁ ∧ g ≫ π₂ = g₂)
    (uniq : ∀ {S : Scheme.{u}} (g g' : S ⟶ Xσ), g ≫ sXσ = g' ≫ sXσ → g ≫ π₁ = g' ≫ π₁ →
      g ≫ π₂ = g' ≫ π₂ → g = g')
    (RR : ∀ {S : Scheme.{u}} (g : S ⟶ Xσ) (v : S ⟶ V), g ≫ π₂ = v ≫ t → g ≫ sXσ = v ≫ sV →
      (g ≫ Φ = v ≫ y₃ ↔ (g ≫ π₁) ≫ Φ₁ = v ≫ z)) :
    ∃ j : pullback Φ₁ z ⟶ pullback Φ y₃, IsOpenImmersion j ∧
      j ≫ pullback.fst Φ y₃ ≫ π₁ = pullback.fst Φ₁ z ∧ j ≫ pullback.snd Φ y₃ = pullback.snd Φ₁ z ∧
      j ≫ pullback.fst Φ y₃ ≫ π₂ = pullback.snd Φ₁ z ≫ t ∧
      ∀ {S : Scheme.{u}} (u : S ⟶ pullback Φ y₃),
        u ≫ pullback.fst Φ y₃ ≫ π₂ = u ≫ pullback.snd Φ y₃ ≫ t → ∃ u' : S ⟶ pullback Φ₁ z,
          u' ≫ j = u := by
  classical
  have hYc : pullback.fst Φ y₃ ≫ Φ = pullback.snd Φ y₃ ≫ y₃ := pullback.condition
  have hZc : pullback.fst Φ₁ z ≫ Φ₁ = pullback.snd Φ₁ z ≫ z := pullback.condition
  have hab : (pullback.fst Φ y₃ ≫ π₂) ≫ Θ = (pullback.snd Φ y₃ ≫ t) ≫ Θ := by
    rw [Category.assoc, Category.assoc, ← hΦκ, ht, ← Category.assoc, hYc, Category.assoc]
  haveI : IsOpenImmersion (pullback.diagonal Θ) := FormallyUnramified.isOpenImmersion_diagonal Θ
  let δ : pullback Φ y₃ ⟶ pullback Θ Θ := pullback.lift _ _ hab
  have hδ1 : δ ≫ pullback.fst Θ Θ = pullback.fst Φ y₃ ≫ π₂ := pullback.lift_fst _ _ _
  have hδ2 : δ ≫ pullback.snd Θ Θ = pullback.snd Φ y₃ ≫ t := pullback.lift_snd _ _ _
  have hc1 : pullback.fst Φ₁ z ≫ sX₁ = pullback.snd Φ₁ z ≫ sV := by
    rw [← hΦ₁, ← hz, ← Category.assoc, hZc, Category.assoc]
  obtain ⟨ζ, hζ1, hζ2⟩ := lift (pullback.snd Φ₁ z ≫ sV) (pullback.fst Φ₁ z)
    (pullback.snd Φ₁ z ≫ t) hc1 (by rw [Category.assoc, htV])
  have hζs : ζ ≫ sXσ = pullback.snd Φ₁ z ≫ sV := by
    rw [← hπ₁, ← Category.assoc, hζ1, hc1]
  have hζΦ : ζ ≫ Φ = pullback.snd Φ₁ z ≫ y₃ :=
    (RR ζ (pullback.snd Φ₁ z) hζ2 hζs).2 (by rw [hζ1]; exact hZc)
  let j₀ : pullback Φ₁ z ⟶ pullback Φ y₃ := pullback.lift ζ (pullback.snd Φ₁ z) hζΦ
  have hj1 : j₀ ≫ pullback.fst Φ y₃ = ζ := pullback.lift_fst _ _ _
  have hj2 : j₀ ≫ pullback.snd Φ y₃ = pullback.snd Φ₁ z := pullback.lift_snd _ _ _
  have hFc : j₀ ≫ δ = (pullback.snd Φ₁ z ≫ t) ≫ pullback.diagonal Θ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hδ1, Category.assoc, pullback.diagonal_fst, Category.comp_id,
        ← Category.assoc, hj1, hζ2]
    · rw [Category.assoc, hδ2, Category.assoc, pullback.diagonal_snd, Category.comp_id,
        ← Category.assoc, hj2]
  let F : pullback Φ₁ z ⟶ pullback δ (pullback.diagonal Θ) :=
    pullback.lift j₀ (pullback.snd Φ₁ z ≫ t) hFc
  have hF1 : F ≫ pullback.fst δ (pullback.diagonal Θ) = j₀ := pullback.lift_fst _ _ _
  have hF2 : F ≫ pullback.snd δ (pullback.diagonal Θ) = pullback.snd Φ₁ z ≫ t :=
    pullback.lift_snd _ _ _
  have hZ'c : pullback.fst δ (pullback.diagonal Θ) ≫ δ =
      pullback.snd δ (pullback.diagonal Θ) ≫ pullback.diagonal Θ := pullback.condition
  have hZ'a : pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃ ≫ π₂ =
      pullback.snd δ (pullback.diagonal Θ) := by
    have := congrArg (fun f => f ≫ pullback.fst Θ Θ) hZ'c
    simpa [hδ1, pullback.diagonal_fst] using this
  have hZ'b : pullback.fst δ (pullback.diagonal Θ) ≫ pullback.snd Φ y₃ ≫ t =
      pullback.snd δ (pullback.diagonal Θ) := by
    have := congrArg (fun f => f ≫ pullback.snd Θ Θ) hZ'c
    simpa [hδ2, pullback.diagonal_snd] using this
  have hcH : (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃ ≫ π₁) ≫ Φ₁ =
      (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.snd Φ y₃) ≫ z := by
    refine (RR (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃)
      (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.snd Φ y₃) ?_ ?_).1 ?_
    · rw [Category.assoc, Category.assoc, hZ'a, ← hZ'b]
    · rw [Category.assoc, Category.assoc, ← hΦs, ← hy₃, ← Category.assoc (pullback.fst Φ y₃) Φ,
        hYc]; simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, hYc]
  let H : pullback δ (pullback.diagonal Θ) ⟶ pullback Φ₁ z :=
    pullback.lift (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃ ≫ π₁)
      (pullback.fst δ (pullback.diagonal Θ) ≫ pullback.snd Φ y₃) (by simpa using hcH)
  have hH1 : H ≫ pullback.fst Φ₁ z =
      pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃ ≫ π₁ := pullback.lift_fst _ _ _
  have hH2 : H ≫ pullback.snd Φ₁ z =
      pullback.fst δ (pullback.diagonal Θ) ≫ pullback.snd Φ y₃ := pullback.lift_snd _ _ _
  have hFH : F ≫ H = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, hH1, reassoc_of% hF1, reassoc_of% hj1, hζ1]
    · simp only [Category.assoc, Category.id_comp, hH2, reassoc_of% hF1, hj2]
  have hHζ : H ≫ ζ = pullback.fst δ (pullback.diagonal Θ) ≫ pullback.fst Φ y₃ := by
    apply uniq
    · simp only [Category.assoc, hζs, reassoc_of% hH2]
      rw [← hy₃, ← hΦs, reassoc_of% hYc]
    · rw [Category.assoc, hζ1, hH1]
      simp only [Category.assoc]
    · simp only [Category.assoc, hζ2, reassoc_of% hH2, hZ'a, hZ'b]
  have hHj : H ≫ j₀ = pullback.fst δ (pullback.diagonal Θ) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hj1, hHζ]
    · rw [Category.assoc, hj2, hH2]
  have hHF : H ≫ F = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hF1, hHj, Category.id_comp]
    · rw [Category.assoc, hF2, ← Category.assoc, hH2, Category.assoc, hZ'b, Category.id_comp]
  haveI : IsIso F := ⟨H, hFH, hHF⟩
  have hjF : j₀ = F ≫ pullback.fst δ (pullback.diagonal Θ) := hF1.symm
  refine ⟨j₀, ?_, ?_, hj2, ?_, ?_⟩
  · rw [hjF]; infer_instance
  · rw [← Category.assoc, hj1, hζ1]
  · rw [← Category.assoc, hj1, hζ2]
  · intro S u hu
    have hc : u ≫ δ = (u ≫ pullback.fst Φ y₃ ≫ π₂) ≫ pullback.diagonal Θ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hδ1, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, hδ2, Category.assoc, pullback.diagonal_snd, Category.comp_id, hu]
    refine ⟨pullback.lift u (u ≫ pullback.fst Φ y₃ ≫ π₂) hc ≫ H, ?_⟩
    rw [Category.assoc, hjF, ← Category.assoc H, hHF, Category.id_comp, pullback.lift_fst]

/-! ### Smoothness of `X_{τ'} ⟶ 𝔸^r` -/

/-- The coordinate projection `𝔸(n; S) ⟶ 𝔸(m; S)` along an injection `m ↪ n` is smooth. -/
private theorem smooth_reindex {S : Scheme.{u}} {m n : Type u} [Finite n] (i : m → n)
    (hi : Function.Injective i) : Smooth (AffineSpace.reindex i S) := by
  classical
  let p := {x : n // x ∉ Set.range i}
  let j : p → n := Subtype.val
  haveI : Finite p := Subtype.finite
  have key : IsPullback (AffineSpace.reindex i S) (AffineSpace.reindex j S)
      (𝔸(m; S) ↘ S) (𝔸(p; S) ↘ S) := by
    have w : AffineSpace.reindex i S ≫ (𝔸(m; S) ↘ S) = AffineSpace.reindex j S ≫ (𝔸(p; S) ↘ S) := by
      rw [AffineSpace.reindex_over, AffineSpace.reindex_over]
    refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
      (fun s => AffineSpace.homOfVector (s.fst ≫ (𝔸(m; S) ↘ S))
        (fun x => if h : x ∈ Set.range i then s.fst.appTop (AffineSpace.coord S h.choose)
          else s.snd.appTop (AffineSpace.coord S ⟨x, h⟩))) ?_ ?_ ?_)
    · intro s
      apply AffineSpace.hom_ext
      · rw [Category.assoc, AffineSpace.reindex_over, AffineSpace.homOfVector_over]
      · intro y
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord]
        have h : i y ∈ Set.range i := ⟨y, rfl⟩
        rw [dif_pos h]
        have : h.choose = y := hi h.choose_spec
        rw [this]
    · intro s
      apply AffineSpace.hom_ext
      · rw [Category.assoc, AffineSpace.reindex_over, AffineSpace.homOfVector_over]
        exact s.condition.symm ▸ rfl
      · intro y
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord]
        have h : j y ∉ Set.range i := y.2
        rw [dif_neg h]
    · intro s l h1 h2
      apply AffineSpace.hom_ext
      · rw [AffineSpace.homOfVector_over, ← h1, Category.assoc, AffineSpace.reindex_over]
      · intro x
        rw [AffineSpace.homOfVector_appTop_coord]
        by_cases hx : x ∈ Set.range i
        · rw [dif_pos hx, ← h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            AffineSpace.reindex_appTop_coord]
          congr 2
          exact hx.choose_spec.symm
        · rw [dif_neg hx, ← h2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            AffineSpace.reindex_appTop_coord]
  exact MorphismProperty.of_isPullback (P := @Smooth) key.flip inferInstance

section SmoothTau

variable {n : ℕ} (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ)

/-- The coordinate vector `χ^{u_j^*}` of `X_{τ'}`. -/
private noncomputable def tauCoord (k : Type u) [Field k] (j : Fin n) :
    Γ(TV k (tauSet u r), ⊤) :=
  (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM (tauSet u r))))).inv
    (chi k (u.dualBasis j) (dualBasis_mem_PM u r j))

/-- The open immersion `X_{τ'} ⟶ 𝔸^n`. -/
private noncomputable def PsiTau (k : Type u) [Field k] :
    TV k (tauSet u r) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  AffineSpace.homOfVector (strT k (tauSet u r)) (fun j => tauCoord u r k j.down)

private theorem isLocalization_of_set (k : Type u) [Field k] (σ : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hmem : ∀ i, u.dualBasis i ∈ PM σ)
    (hσ : σ = ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))
    (inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM σ)))
    (hinst : ∀ x, algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM σ)) x =
      (MvPolynomial.aeval (R := k) fun j : ULift.{u} (Fin n) =>
        (chi k (u.dualBasis j.down) (hmem j.down) :
          supportedSubalgebra k (PM σ))) x) :
    IsLocalization.Away (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)ᶜ,
      (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))
      (supportedSubalgebra k (PM σ)) := by
  classical
  subst hσ
  have key := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ)
    (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)))
    (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)
  have hdb : ∀ i : ULift.{u} (Fin n),
      (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i =
        u.dualBasis i.down := by
    intro i; ext x; simp [Module.Basis.dualBasis_apply]
  let keyInst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM
      ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) :=
    (MvPolynomial.aeval (R := k) fun i => (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ))
      ((u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i ∧
          ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩ : _)).toRingHom.toAlgebra
  have key' : @IsLocalization.Away _ _ (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) =>
      (j.down : ℕ) < r)ᶜ, (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k)) _ _ keyInst := key
  have : inst = keyInst := by
    refine Algebra.algebra_ext _ _ (fun x => ?_)
    rw [hinst]
    show _ = (MvPolynomial.aeval _) x
    congr 2
    funext j
    apply Subtype.ext
    simp [chi, hdb]
  rw [this]
  exact key'

private theorem tauSet_eq_hull :
    tauSet u r = ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
  classical
  unfold tauSet
  congr 3
  ext v
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l⟩, hl, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.down, hi, by simp⟩

/-- The ring map `k[x_j] → k[P_{τ'}]`, `x_j ↦ χ^{u_j^*}`. -/
private noncomputable def thetaTau (k : Type u) [Field k] :
    MvPolynomial (ULift.{u} (Fin n)) k →+* supportedSubalgebra k (PM (tauSet u r)) :=
  (MvPolynomial.aeval (R := k) fun j : ULift.{u} (Fin n) =>
    (chi k (u.dualBasis j.down) (dualBasis_mem_PM u r j.down) :
      supportedSubalgebra k (PM (tauSet u r)))).toRingHom

private theorem PsiTau_eq (k : Type u) [Field k] :
    PsiTau u r k = Spec.map (CommRingCat.ofHom (thetaTau u r k)) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).inv := by
  apply AffineSpace.hom_ext
  · rw [PsiTau, AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    simp [thetaTau]
  · intro j
    rw [PsiTau, AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord, appTop_specMap_inv']
    simp [thetaTau, tauCoord]

private theorem isOpenImmersion_PsiTau (k : Type u) [Field k] : IsOpenImmersion (PsiTau u r k) := by
  classical
  rw [PsiTau_eq]
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM (tauSet u r))) :=
    (thetaTau u r k).toAlgebra
  haveI := isLocalization_of_set u r k (tauSet u r) (dualBasis_mem_PM u r) (tauSet_eq_hull u r)
    inferInstance (fun x => rfl)
  haveI := IsOpenImmersion.of_isLocalization (S := supportedSubalgebra k (PM (tauSet u r)))
    (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)ᶜ,
      (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))
  infer_instance

/-- **`X_{τ'} ⟶ 𝔸^r` is smooth**: the coordinates are `χ^{u_l^*}`, `l < r`. -/
private theorem smooth_tauToA (k : Type u) [Field k] (hr : r ≤ n) :
    Smooth (AffineSpace.homOfVector (strT k (tauSet u r))
      (fun j : ULift.{u} (Fin r) => tauCoord u r k (Fin.castLE hr j.down))) := by
  haveI := isOpenImmersion_PsiTau u r k
  have hi : Function.Injective (fun j : ULift.{u} (Fin r) => (ULift.up (Fin.castLE hr j.down) :
      ULift.{u} (Fin n))) := fun a b h => by
    have := congrArg ULift.down h
    exact ULift.down_injective (Fin.castLE_injective hr this)
  have := smooth_reindex (S := Spec (.of k)) _ hi
  have e : AffineSpace.homOfVector (strT k (tauSet u r))
      (fun j : ULift.{u} (Fin r) => tauCoord u r k (Fin.castLE hr j.down)) =
      PsiTau u r k ≫ AffineSpace.reindex (fun j : ULift.{u} (Fin r) =>
        (ULift.up (Fin.castLE hr j.down) : ULift.{u} (Fin n))) (Spec (.of k)) := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over, PsiTau,
        AffineSpace.homOfVector_over]
    · intro j
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.reindex_appTop_coord, PsiTau, AffineSpace.homOfVector_appTop_coord]
  rw [e]
  infer_instance

end SmoothTau

/-- The coordinate morphism `V₁ ⟶ 𝔸^r` of an étale cover of a smooth `V'' ⟶ X_{τ'}` is smooth. -/
private theorem smooth_homOfVector_comp {k : Type u} [Field k] {n : ℕ}
    (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ) (hr : r ≤ n) {V'' V₁ : Scheme.{u}}
    (y : V'' ⟶ TV k (tauSet u r)) (hy : Smooth y) (sV'' : V'' ⟶ Spec (.of k))
    (hyk : y ≫ strT k (tauSet u r) = sV'') (e₀ : V₁ ⟶ V'') [Etale e₀]
    (s : Fin n → Γ(TV k (tauSet u r), ⊤)) (hs : ∀ l, s l = tauCoord u r k l) :
    Smooth (AffineSpace.homOfVector (e₀ ≫ sV'') (fun j : ULift.{u} (Fin r) =>
      e₀.appTop (y.appTop (s (Fin.castLE hr j.down))))) := by
  haveI := smooth_tauToA u r k hr
  have e : AffineSpace.homOfVector (e₀ ≫ sV'') (fun j : ULift.{u} (Fin r) =>
      e₀.appTop (y.appTop (s (Fin.castLE hr j.down)))) = e₀ ≫ y ≫
      AffineSpace.homOfVector (strT k (tauSet u r))
        (fun j : ULift.{u} (Fin r) => tauCoord u r k (Fin.castLE hr j.down)) := by
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc,
        AffineSpace.homOfVector_over, hyk]
    · intro j
      rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        hs]
  rw [e]
  haveI := hy
  infer_instance

/-! ### Generic scheme-theoretic lemmas -/

/-- An integral affine open neighbourhood of a point of a normal scheme locally of finite type
over a field, inside a prescribed open set. -/
private theorem exists_affine_integral_open {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [IsNormal X] (x : X) (U : Set X)
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ O : X.Opens, IsAffineOpen O ∧ x ∈ O ∧ (O : Set X) ⊆ U ∧
      AlgebraicGeometry.IsVariety k (Scheme.Opens.ι O ≫ sX) ∧ IsNormal (Scheme.Opens.toScheme O) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  obtain ⟨⟨V, hV, hVint, -⟩, -⟩ :=
    MMP.exists_opens_connectedComponents_isIntegral_of_isNormal (X := X)
  have hxV : x ∈ V (ConnectedComponents.mk x) := by
    rw [← SetLike.mem_coe, hV]; rfl
  have hVo : IsOpen (V (ConnectedComponents.mk x) : Set X) := (V _).isOpen
  obtain ⟨O, hOaff, hxO, hOU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Scheme.isBasis_affineOpens X)
      (show x ∈ (⟨_, hVo.inter hU⟩ : TopologicalSpace.Opens X) from ⟨hxV, hxU⟩)
  have hOaff' : IsAffineOpen O := hOaff
  haveI : IsAffine (Scheme.Opens.toScheme O) := hOaff'
  haveI : IsIntegral (V (ConnectedComponents.mk x)) := (hVint _).1
  haveI : Nonempty (Scheme.Opens.toScheme O) := ⟨⟨x, hxO⟩⟩
  have hOV : O ≤ V (ConnectedComponents.mk x) := fun y hy => (hOU hy).1
  haveI : IsIntegral (Scheme.Opens.toScheme O) := isIntegral_of_isOpenImmersion (X.homOfLE hOV)
  haveI : IsNormal (Scheme.Opens.toScheme O) := isNormal_open O
  refine ⟨O, hOaff', hxO, fun y hy => (hOU hy).2, ?_, inferInstance⟩
  exact (Mori.isVariety_iff k (Scheme.Opens.ι O ≫ sX)).2
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

section BaseChange

variable {X S V₂ V₃ W₂ : Scheme.{u}} (a : X ⟶ S) (b : V₂ ⟶ S) (ρ : V₃ ⟶ V₂)
  (C : W₂ ⟶ pullback a b)

/-- The map `X ×_S V₃ ⟶ X ×_S V₂`. -/
private noncomputable def ppMap : pullback a (ρ ≫ b) ⟶ pullback a b :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ρ) (by simp [pullback.condition])

@[reassoc] private theorem ppMap_fst :
    ppMap a b ρ ≫ pullback.fst a b = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem ppMap_snd :
    ppMap a b ρ ≫ pullback.snd a b = pullback.snd _ _ ≫ ρ :=
  pullback.lift_snd _ _ _

private theorem isPullback_ppMap :
    IsPullback (pullback.snd a (ρ ≫ b)) (ppMap a b ρ) ρ (pullback.snd a b) := by
  refine (IsPullback.of_isLimit' ⟨by simp [ppMap_snd]⟩ (PullbackCone.IsLimit.mk _
    (fun s => pullback.lift (s.fst ≫ pullback.fst a b) s.snd (by
      have := s.condition
      rw [Category.assoc, pullback.condition, ← Category.assoc, this, Category.assoc]))
    ?_ ?_ ?_)).flip
  · intro s
    apply pullback.hom_ext
    · simp [ppMap_fst]
    · simp [ppMap_snd]
      exact s.condition.symm
  · intro s
    simp
  · intro s m h1 h2
    apply pullback.hom_ext
    · simp [← h1, ppMap_fst]
    · simpa using h2

/-- The base change of `C : W₂ ⟶ X ×_S V₂` along `ρ`. -/
private noncomputable def bcMap : pullback (C ≫ pullback.snd a b) ρ ⟶ pullback a (ρ ≫ b) :=
  pullback.lift (pullback.fst _ _ ≫ C ≫ pullback.fst a b) (pullback.snd _ _)
    (by
      have h := pullback.condition (f := C ≫ pullback.snd a b) (g := ρ)
      simp only [Category.assoc]
      rw [pullback.condition (f := a) (g := b), ← Category.assoc C,
        ← Category.assoc (pullback.fst _ _), h]
      simp)

@[reassoc] private theorem bcMap_fst :
    bcMap a b ρ C ≫ pullback.fst a (ρ ≫ b) = pullback.fst _ _ ≫ C ≫ pullback.fst a b :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem bcMap_snd :
    bcMap a b ρ C ≫ pullback.snd a (ρ ≫ b) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

private theorem isPullback_bcMap :
    IsPullback (bcMap a b ρ C) (pullback.fst (C ≫ pullback.snd a b) ρ) (ppMap a b ρ) C := by
  have outer : IsPullback (bcMap a b ρ C ≫ pullback.snd a (ρ ≫ b)) (pullback.fst _ _) ρ
      (C ≫ pullback.snd a b) := by
    rw [bcMap_snd]; exact (IsPullback.of_hasPullback (C ≫ pullback.snd a b) ρ).flip
  refine IsPullback.of_right outer ?_ (isPullback_ppMap a b ρ)
  apply pullback.hom_ext
  · simp [ppMap_fst, bcMap_fst]
  · simpa [ppMap_snd, bcMap_snd, bcMap_snd_assoc, ppMap_snd_assoc] using
      (pullback.condition (f := C ≫ pullback.snd a b) (g := ρ)).symm

private theorem etale_bcMap [Etale C] : Etale (bcMap a b ρ C) :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_bcMap a b ρ C).flip ‹_›

/-- The base change of `C` along `ρ`, with the map to `V₂` given as `w = C ≫ snd`. -/
private noncomputable def bcMap' (w : W₂ ⟶ V₂) (hw : C ≫ pullback.snd a b = w) :
    pullback w ρ ⟶ pullback a (ρ ≫ b) :=
  pullback.lift (pullback.fst _ _ ≫ C ≫ pullback.fst a b) (pullback.snd _ _)
    (by
      have h := pullback.condition (f := w) (g := ρ)
      simp only [Category.assoc]
      rw [pullback.condition (f := a) (g := b), ← Category.assoc C, hw,
        ← Category.assoc (pullback.fst _ _), h]
      simp)

@[reassoc] private theorem bcMap'_fst (w : W₂ ⟶ V₂) (hw : C ≫ pullback.snd a b = w) :
    bcMap' a b ρ C w hw ≫ pullback.fst a (ρ ≫ b) = pullback.fst _ _ ≫ C ≫ pullback.fst a b :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem bcMap'_snd (w : W₂ ⟶ V₂) (hw : C ≫ pullback.snd a b = w) :
    bcMap' a b ρ C w hw ≫ pullback.snd a (ρ ≫ b) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

private theorem etale_bcMap' [Etale C] (w : W₂ ⟶ V₂) (hw : C ≫ pullback.snd a b = w) :
    Etale (bcMap' a b ρ C w hw) := by
  subst hw
  exact etale_bcMap a b ρ C

end BaseChange

/-! ### Reducedness -/

/-- Étale morphisms over a field have reduced source. -/
private theorem isReduced_of_etale_field {K : Type u} [Field K] {F : Scheme.{u}}
    (s : F ⟶ Spec (.of K)) [Etale s] : IsReduced F := by
  haveI : ∀ y : F, _root_.IsReduced (F.presheaf.stalk y) := fun y => by
    obtain ⟨K', _, _, _, _, j, hj, hr, -⟩ :=
      MMP.Etale.exists_isOpenImmersion_spec_field_of_etale s y
    obtain ⟨s0, hs0⟩ : y ∈ Set.range j := by rw [hr]; rfl
    subst hs0
    haveI : _root_.IsReduced ((Spec (.of K')).presheaf.stalk s0) := inferInstance
    haveI : IsIso (j.stalkMap s0) := inferInstance
    exact isReduced_of_injective (j.stalkMap s0).hom
      (ConcreteCategory.bijective_of_isIso (j.stalkMap s0)).1
  exact isReduced_of_isReduced_stalk F

/-- Étale over a reduced locally noetherian scheme implies reduced. -/
private theorem isReduced_of_etale {T Z : Scheme.{u}} (m : T ⟶ Z) [Etale m] [IsReduced Z]
    [IsLocallyNoetherian Z] : IsReduced T := by
  haveI : GeometricallyReduced m := ⟨fun K _ y Z' fst snd hP => by
    haveI : Etale snd := MorphismProperty.of_isPullback hP inferInstance
    exact isReduced_of_etale_field snd⟩
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian m

/-- The scheme-theoretic preimage of a prime divisor under an étale morphism is reduced. -/
private theorem isReduced_comap_primeDivisor {B V : Scheme.{u}} [IsLocallyNoetherian B]
    (E : Mori.PrimeDivisor B) (q : V ⟶ B) [Etale q] :
    IsReduced (E.idealSheaf.comap q).subscheme := by
  haveI := E.integral
  haveI : IsLocallyNoetherian E.idealSheaf.subscheme := inferInstance
  haveI : Etale (pullback.snd q E.idealSheaf.subschemeι) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback q E.idealSheaf.subschemeι)
      inferInstance
  haveI : IsReduced (pullback q E.idealSheaf.subschemeι) :=
    isReduced_of_etale (pullback.snd q E.idealSheaf.subschemeι)
  exact isReduced_of_isOpenImmersion (E.idealSheaf.comapIso q).hom

/-- A scheme smooth over a field is reduced. -/
private theorem isReduced_of_smooth_field {k : Type u} [Field k] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (.of k)) [Smooth s] : IsReduced Z := by
  haveI : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x =>
    haveI := isRegularLocalRing_stalk_of_smooth_over_field s x
    haveI := IsRegularLocalRing.isDomain (Z.presheaf.stalk x)
    isReduced_of_noZeroDivisors
  exact isReduced_of_isReduced_stalk _

/-- An algebra smooth over a field is reduced. -/
private theorem isReduced_of_smooth_algebra {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [Algebra.Smooth k T] : _root_.IsReduced T := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k T))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 inferInstance)
  haveI := isReduced_of_smooth_field (Spec.map (CommRingCat.ofHom (algebraMap k T)))
  haveI : _root_.IsReduced Γ(Spec (.of T), ⊤) := inferInstance
  exact isReduced_of_injective (Scheme.ΓSpecIso (.of T)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of T)).inv).1

/-- If `S` is smooth over `k[T]` (via `T ↦ z`), then `(z)` is a radical ideal of `S`. -/
private theorem isRadical_span_of_smooth_polynomial {k S : Type u} [Field k] [CommRing S]
    [Algebra k S] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
    [Algebra.Smooth (Polynomial k) S] :
    (Ideal.span {algebraMap (Polynomial k) S Polynomial.X}).IsRadical := by
  letI : Algebra (Polynomial k) k := (Polynomial.evalRingHom (0 : k)).toAlgebra
  haveI : IsScalarTower k (Polynomial k) k :=
    IsScalarTower.of_algebraMap_eq (fun a => by simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth k (k ⊗[Polynomial k] S) := Algebra.Smooth.baseChange (Polynomial k) S k
  haveI : _root_.IsReduced (k ⊗[Polynomial k] S) :=
    isReduced_of_smooth_algebra (k := k) (T := k ⊗[Polynomial k] S)
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hker : RingHom.ker (algebraMap (Polynomial k) k) = I := by
    show RingHom.ker (Polynomial.evalRingHom (0 : k)) = I
    rw [Polynomial.ker_evalRingHom]; simp [I]
  have hsurj : Function.Surjective (algebraMap (Polynomial k) k) := fun a =>
    ⟨Polynomial.C a, by simp [RingHom.algebraMap_toAlgebra]⟩
  let e1 : ((Polynomial k) ⧸ I) ≃ₐ[Polynomial k] k :=
    (Ideal.quotientEquivAlgOfEq (Polynomial k) hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (Polynomial k) k) hsurj)
  let e0 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  let e2 : S ⊗[Polynomial k] ((Polynomial k) ⧸ I) ≃ₐ[S] S ⊗[Polynomial k] k :=
    Algebra.TensorProduct.congr AlgEquiv.refl e1
  let e3 := Algebra.TensorProduct.comm (Polynomial k) S k
  let e : (S ⧸ Ideal.map (algebraMap (Polynomial k) S) I) ≃+* k ⊗[Polynomial k] S :=
    ((e0.trans e2).toRingEquiv.trans e3.toRingEquiv)
  have hmap : Ideal.map (algebraMap (Polynomial k) S) I =
      Ideal.span {algebraMap (Polynomial k) S Polynomial.X} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  rw [Ideal.isRadical_iff_quotient_reduced, ← hmap]
  exact isReduced_of_injective e.toRingHom e.injective

set_option maxHeartbeats 800000 in
/-- The coordinate of a smooth morphism to the affine line generates a radical ideal. -/
private theorem isRadical_span_coord_of_smooth {k : Type u} [Field k] {V : Scheme.{u}}
    [IsAffine V]
    (sV : V ⟶ Spec (.of k)) (π : V ⟶ 𝔸(PUnit.{u + 1}; Spec (.of k))) [Smooth π]
    (hπ : π ≫ (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)) = sV) :
    (Ideal.span {π.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit)}).IsRadical := by
  let Φ := AffineSpace.SpecIso PUnit.{u + 1} (.of k)
  haveI : Smooth (π ≫ Φ.hom) := inferInstance
  have h1 : RingHom.Smooth (π ≫ Φ.hom).appTop.hom :=
    HasRingHomProperty.appTop @Smooth (π ≫ Φ.hom) inferInstance
  let π' : MvPolynomial PUnit.{u + 1} k →+* Γ(V, ⊤) :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv ≫ (π ≫ Φ.hom).appTop).hom
  have h2 : RingHom.Smooth π' :=
    (RingHom.Smooth.respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv (π ≫ Φ.hom).appTop).2 h1
  letI : Algebra k Γ(V, ⊤) := (ringOfStr sV).toAlgebra
  set z := π.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) with hz
  have hX : π' (MvPolynomial.X PUnit.unit) = z := by
    show (π ≫ Φ.hom).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv
      (MvPolynomial.X PUnit.unit)) = z
    have e : (Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv
        (MvPolynomial.X PUnit.unit) =
        Φ.inv.appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) :=
      (AffineSpace.SpecIso_inv_appTop_coord (.of k) PUnit.unit).symm
    rw [e, Scheme.Hom.comp_appTop]
    show π.appTop (Φ.hom.appTop (Φ.inv.appTop _)) = z
    have h3 := congrArg (fun F => (CommRingCat.Hom.hom (Scheme.Hom.appTop F))
      (AffineSpace.coord (Spec (.of k)) PUnit.unit)) Φ.hom_inv_id
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
      CommRingCat.id_apply] at h3
    rw [h3]
  have hC : ∀ a : k, π' (MvPolynomial.C a) = algebraMap k Γ(V, ⊤) a := by
    intro a
    show (π ≫ Φ.hom).appTop ((Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv
      (MvPolynomial.C a)) = ringOfStr sV a
    have e1 : (Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv (MvPolynomial.C a) =
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial PUnit.{u + 1} k))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv a) :=
      (congrArg (fun F => F.hom a) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial PUnit.{u + 1} k))))
    have e2 : (π ≫ Φ.hom) ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial PUnit.{u + 1} k)) = sV := by
      rw [Category.assoc, ← hπ]
      congr 1
      have this : Φ.inv ≫ (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial PUnit.{u + 1} k)) :=
        AffineSpace.SpecIso_inv_over (.of k)
      calc Φ.hom ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial PUnit.{u + 1} k)) =
          Φ.hom ≫ (Φ.inv ≫ (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k))) :=
            congrArg (Φ.hom ≫ ·) this.symm
        _ = _ := Iso.hom_inv_id_assoc _ _
    rw [e1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e2]
    rfl
  have hπ' : π' = (Polynomial.aeval z).toRingHom.comp
      (MvPolynomial.pUnitAlgEquiv k : MvPolynomial PUnit.{u + 1} k →+* Polynomial k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · show π' (MvPolynomial.C a) = (Polynomial.aeval z) ((MvPolynomial.pUnitAlgEquiv k)
        (MvPolynomial.C a))
      rw [hC, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
    · obtain rfl : i = PUnit.unit := rfl
      show π' (MvPolynomial.X PUnit.unit) = (Polynomial.aeval z) ((MvPolynomial.pUnitAlgEquiv k)
        (MvPolynomial.X PUnit.unit))
      rw [hX]
      simp [MvPolynomial.pUnitAlgEquiv]
  let eR : MvPolynomial PUnit.{u + 1} k ≃+* Polynomial k :=
    (MvPolynomial.pUnitAlgEquiv k).toRingEquiv
  let gg : Polynomial k →+* Γ(V, ⊤) := (Polynomial.aeval z).toRingHom
  have h3 : RingHom.Smooth gg := by
    refine (RingHom.Smooth.respectsIso.cancel_left_isIso eR.toCommRingCatIso.hom
      (CommRingCat.ofHom gg)).1 ?_
    convert h2 using 1
    exact hπ'.symm
  letI : Algebra (Polynomial k) Γ(V, ⊤) := gg.toAlgebra
  haveI : IsScalarTower k (Polynomial k) Γ(V, ⊤) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      show algebraMap k Γ(V, ⊤) a = gg (algebraMap k (Polynomial k) a)
      exact ((Polynomial.aeval z).commutes a).symm)
  haveI : Algebra.Smooth (Polynomial k) Γ(V, ⊤) := RingHom.smooth_algebraMap.1 h3
  have := isRadical_span_of_smooth_polynomial (k := k) (S := Γ(V, ⊤))
  have e : algebraMap (Polynomial k) Γ(V, ⊤) Polynomial.X = z := by
    show (Polynomial.aeval z) Polynomial.X = z
    exact Polynomial.aeval_X z
  rwa [e] at this

/-- The coordinates of a smooth morphism to affine space generate radical ideals. -/
private theorem isRadical_span_coord {k : Type u} [Field k] {V : Scheme.{u}} [IsAffine V]
    {ι : Type u} [Finite ι] (sV : V ⟶ Spec (.of k)) (zmor : V ⟶ 𝔸(ι; Spec (.of k)))
    [Smooth zmor] (hz : zmor ≫ (𝔸(ι; Spec (.of k)) ↘ Spec (.of k)) = sV) (j : ι) :
    (Ideal.span {zmor.appTop (AffineSpace.coord (Spec (.of k)) j)}).IsRadical := by
  have hi : Function.Injective (fun _ : PUnit.{u + 1} => j) := fun _ _ _ => rfl
  haveI := smooth_reindex (S := Spec (.of k)) (fun _ : PUnit.{u + 1} => j) hi
  have := isRadical_span_coord_of_smooth sV
    (zmor ≫ AffineSpace.reindex (fun _ : PUnit.{u + 1} => j) (Spec (.of k)))
    (by rw [Category.assoc, AffineSpace.reindex_over, hz])
  have e : (zmor ≫ AffineSpace.reindex (fun _ : PUnit.{u + 1} => j) (Spec (.of k))).appTop
      (AffineSpace.coord (Spec (.of k)) PUnit.unit) =
      zmor.appTop (AffineSpace.coord (Spec (.of k)) j) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]
  rwa [e] at this

/-- The scheme-theoretic preimage of a prime divisor under an étale morphism from an affine
scheme is the closed subscheme cut out by a function `z` generating a radical ideal and having
the same zero locus. -/
private theorem comap_primeDivisor_eq_ofIdealTop {B V : Scheme.{u}} [IsLocallyNoetherian B]
    [IsAffine V] (E : Mori.PrimeDivisor B) (q : V ⟶ B) [Etale q] (z : Γ(V, ⊤))
    (hz : (Ideal.span {z}).IsRadical)
    (hsupp : q.base ⁻¹' (E.support : Set B) = V.zeroLocus {z}) :
    E.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z}) := by
  haveI := isReduced_comap_primeDivisor E q
  set L := E.idealSheaf.comap q with hL
  set R := Scheme.IdealSheafData.ofIdealTop (Ideal.span {z}) with hR
  have hLR : L.support = R.support := by
    apply SetLike.coe_injective
    rw [hR, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, ← hsupp, hL,
      Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : L = Scheme.IdealSheafData.vanishingIdeal L.support :=
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme L _ rfl
  rw [h1, hLR, Scheme.IdealSheafData.vanishingIdeal_support]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.radical_ideal]
  have hRtop : R.ideal ⟨⊤, isAffineOpen_top V⟩ = Ideal.span {z} := by
    rw [hR, Scheme.IdealSheafData.ofIdealTop_ideal]
    simp
  rw [hRtop]
  exact hz.radical

/-! ### The twisting open immersion -/

section TwistOI

variable {k : Type u} [Field k] {n r : ℕ} (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))

/-- The projection `ℤ^n → ℤ^{J}` onto the coordinates `l ≥ r`. -/
private noncomputable def PrJ : (Fin n → ℤ) →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ) :=
  LinearMap.pi fun j => u.dualBasis j.1

private lemma PrJ_mapsTo : Set.MapsTo ((PrJ (r := r) u).baseChange ℝ) (tauSet u r)
    ({0} : Set (ℝ ⊗[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) :=
  fun _ hv => Pr_baseChange_zero u hv

/-- The toric morphism `X_{τ'} ⟶ T_{ℤ^J}`. -/
private noncomputable def kappaMor (k : Type u) [Field k] :
    TV k (tauSet u r) ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) (PrJ (r := r) u)
    (PrJ (r := r) u).dualMap (fun _ _ => rfl) (PrJ_mapsTo u)

/-- The toric morphism `T_{N₂} ⟶ T_{ℤ^J}` of `φ₂`. -/
private noncomputable def thetaMor (k : Type u) [Field k] {N₂ : Type} [AddCommGroup N₂]
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)) :
    TV k ({0} : Set (ℝ ⊗[ℤ] N₂)) ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ₂ φ₂.dualMap (fun _ _ => rfl)
    (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (map_zero _)))

private lemma etale_thetaMor [CharZero k] {N₂ : Type} [AddCommGroup N₂] [Module.Free ℤ N₂]
    [Module.Finite ℤ N₂] (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))
    (hinj : Function.Injective φ₂) (hidx : (LinearMap.range φ₂).toAddSubgroup.index ≠ 0) :
    Etale (thetaMor (r := r) k φ₂) :=
  (isFinite_and_etale_toricMorphism_zero_of_injective k φ₂ hinj
    (Nat.cast_ne_zero.2 hidx).isUnit).2

variable (hr : r ≤ n) {N : Type} [AddCommGroup N] {N₁ : Submodule ℤ N} {N₂ : Type}
  [AddCommGroup N₂] (sp : Split N₁ N₂) (φ : N →ₗ[ℤ] (Fin n → ℤ)) (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
  {σ : Set (ℝ ⊗[ℤ] N)} {σ₁ : Set (ℝ ⊗[ℤ] N₁)}

private lemma XΦ_kappa (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))
    (hrel : ∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m)) :
    XΦ (k := k) u φ hφσ ≫ kappaMor u k = Split.π₂ sp hp₂ ≫ thetaMor (r := r) k φ₂ := by
  apply hom_ext_ev
  · rw [Category.assoc, Category.assoc]
    have h1 : kappaMor (r := r) u k ≫ strT k ({0} : Set (ℝ ⊗[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) =
        strT k (tauSet u r) := toricMorphism_str k _ _
    have h2 : thetaMor (r := r) k φ₂ ≫ strT k ({0} : Set (ℝ ⊗[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) =
        strT k ({0} : Set (ℝ ⊗[ℤ] N₂)) := toricMorphism_str k _ _
    rw [h1, h2, toricMorphism_str k φ hφσ, Split.π₂_str]
  · intro m hm
    unfold kappaMor thetaMor
    rw [ev_toricMorphism _ _ _ m hm, ev_toricMorphism _ _ _ m hm]
    unfold XΦ Split.π₂
    have e1 := ev_toricMorphism (k := k) φ hφσ (𝟙 (TV k σ)) ((PrJ (r := r) u).dualMap m)
      (dualMap_mem_PM _ (PrJ_mapsTo u) hm)
    have e2 := ev_toricMorphism (k := k) sp.pr₂ hp₂ (𝟙 (TV k σ)) (φ₂.dualMap m)
      (dualMap_mem_PM _ (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 (map_zero _))) hm)
    rw [Category.id_comp] at e1 e2
    rw [e1, e2]
    refine ev_congr _ ?_ _ _
    ext x
    show m (PrJ (r := r) u (φ x)) = m (φ₂ (sp.pr₂ x))
    rw [hrel x]
    rfl

/-- **The twisted fibre product is an open subscheme of `X_σ ×_{X_{τ'}} V`.** -/
private theorem exists_twist_openImmersion [CharZero k] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    (h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) σ₁ σ)
    (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) σ σ₁)
    (hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) σ ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (hφ₁σ : Set.MapsTo (φ₁.baseChange ℝ) σ₁ (orthantSet r))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m))
    (hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin n, r ≤ (l : ℕ) → u.dualBasis l (φ m) = 0)
    (φ₂ : N₂ →ₗ[ℤ] ({l : Fin n // r ≤ (l : ℕ)} → ℤ)) (hinj : Function.Injective φ₂)
    (hidx : (LinearMap.range φ₂).toAddSubgroup.index ≠ 0)
    (hrel : ∀ m, φ₂ (sp.pr₂ m) = fun j => u.dualBasis j.1 (φ m))
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) (y₃ : V ⟶ TV k (tauSet u r))
    (t : V ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] N₂))) (ε : Fin r → Γ(V, ⊤))
    (hε : ∀ j, ε j * ev t (gam u hr sp φ j) (mem_PM_zero _) = 1)
    (hy₃ : y₃ ≫ strT k (tauSet u r) = sV)
    (ht : t ≫ thetaMor (r := r) k φ₂ = y₃ ≫ kappaMor u k) :
    ∃ j : pullback (Phi1 (k := k) φ₁ hφ₁σ)
        (AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin r) =>
          ε j.down * ev y₃ (u.dualBasis (Fin.castLE hr j.down)) (dualBasis_mem_PM u r _))) ⟶
        pullback (XΦ (k := k) u φ hφσ) y₃,
      IsOpenImmersion j ∧ j ≫ pullback.fst _ _ ≫ Split.π₁ sp hp₁ = pullback.fst _ _ ∧
      j ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ {S : Scheme.{u}} (w : S ⟶ pullback (XΦ (k := k) u φ hφσ) y₃),
        w ≫ pullback.fst _ _ ≫ Split.π₂ sp hp₂ = w ≫ pullback.snd _ _ ≫ t →
          ∃ w' : S ⟶ pullback (Phi1 (k := k) φ₁ hφ₁σ)
            (AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin r) =>
              ε j.down * ev y₃ (u.dualBasis (Fin.castLE hr j.down)) (dualBasis_mem_PM u r _))),
            w' ≫ j = w := by
  haveI := etale_thetaMor (r := r) (k := k) φ₂ hinj hidx
  have hyt : ∀ (l : Fin n) (hl : r ≤ (l : ℕ)),
      ev y₃ (u.dualBasis l) (dualBasis_mem_PM u r l) =
        ev t (φ₂.dualMap (LinearMap.proj ⟨l, hl⟩)) (mem_PM_zero _) := by
    intro l hl
    have h := congrArg (fun g => ev g (LinearMap.proj ⟨l, hl⟩) (mem_PM_zero _)) ht
    simp only [thetaMor, kappaMor] at h
    rw [ev_toricMorphism _ _ _ _ (mem_PM_zero _), ev_toricMorphism _ _ _ _ (mem_PM_zero _)] at h
    refine (ev_congr _ ?_ _ _).trans h.symm
    ext x
    rfl
  have hΦs : XΦ (k := k) u φ hφσ ≫ strT k (tauSet u r) = strT k σ := toricMorphism_str k φ hφσ
  have htV : t ≫ strT k ({0} : Set (ℝ ⊗[ℤ] N₂)) = sV := by
    have h1 : thetaMor (r := r) k φ₂ ≫ strT k ({0} : Set (ℝ ⊗[ℤ]
        ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) = strT k ({0} : Set (ℝ ⊗[ℤ] N₂)) :=
      toricMorphism_str k _ _
    have h2 : kappaMor (r := r) u k ≫ strT k ({0} : Set (ℝ ⊗[ℤ]
        ({l : Fin n // r ≤ (l : ℕ)} → ℤ))) = strT k (tauSet u r) := toricMorphism_str k _ _
    rw [← h1, ← Category.assoc, ht, Category.assoc, h2, hy₃]
  obtain ⟨j, hj, h1, h2, -, h4⟩ := exists_isOpenImmersion_twist
    (strT k σ) (strT k σ₁) (strT k ({0} : Set (ℝ ⊗[ℤ] N₂)))
    (𝔸(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k)) sV (strT k (tauSet u r))
    (XΦ u φ hφσ) (Split.π₁ sp hp₁) (Split.π₂ sp hp₂) (thetaMor (r := r) k φ₂)
    (kappaMor u k) (Phi1 φ₁ hφ₁σ) y₃ t
    (AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin r) =>
      ε j.down * ev y₃ (u.dualBasis (Fin.castLE hr j.down)) (dualBasis_mem_PM u r _)))
    (XΦ_kappa u sp φ hp₂ hφσ φ₂ hrel) ht (Split.π₁_str sp hp₁) (Phi1_over φ₁ hφ₁σ)
    (AffineSpace.homOfVector_over _ _) htV hΦs hy₃
    (fun {S} s g₁ g₂ e1 e2 => by
      obtain ⟨g, e1', e2', -⟩ := Split.exists_lift sp hp₁ hp₂ h₁ s g₁ g₂ e1 e2
      exact ⟨g, e1', e2'⟩)
    (fun {S} g g' hk e1 e2 => Split.hom_ext_prod sp hp₁ hp₂ h₁ g g' hk e1 e2)
    (fun {S} g v hgt hgs => twist_iff u hr sp φ φ₁ h₁ hp₁ hp₂ hφσ hφ₁σ hφ₁ hN₁ φ₂ hrel sV y₃ t ε
      hε hyt hy₃ g v hgt hgs)
  exact ⟨j, hj, h1, h2, h4⟩

/-- Characters of the torus are units. -/
private lemma isUnit_ev_zero {N' : Type} [AddCommGroup N'] {S : Scheme.{u}}
    (t : S ⟶ TV k ({0} : Set (ℝ ⊗[ℤ] N'))) (m : Module.Dual ℤ N') :
    IsUnit (ev t m (mem_PM_zero m)) := by
  refine isUnit_iff_exists_inv.2 ⟨ev t (-m) (mem_PM_zero _), ?_⟩
  rw [← ev_add t m (-m) (mem_PM_zero _) (mem_PM_zero _),
    ev_congr t (add_neg_cancel m) _ (PM _).zero_mem, ev_zero]

end TwistOI

/-! ### The toric boundary of a split cone -/

section Boundary

private lemma pairing_dualMap_baseChange {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (v : ℝ ⊗[ℤ] A) (m : ℝ ⊗[ℤ] Module.Dual ℤ B) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ B →ₗ[ℤ] Module.Dual ℤ B).flip
      (f.baseChange ℝ v) m =
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ A →ₗ[ℤ] Module.Dual ℤ A).flip v
      (f.dualMap.baseChange ℝ m) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a n =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul b φ => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {N₁ : Submodule ℤ N}
  {N₂ : Type} [AddCommGroup N₂] (sp : Split N₁ N₂)

private lemma Split.baseChange_ι₁_pr₁_of_pr₂ {v : ℝ ⊗[ℤ] N}
    (h : sp.pr₂.baseChange ℝ v = 0) :
    N₁.subtype.baseChange ℝ (sp.pr₁.baseChange ℝ v) = v := sp.eq_of_pr₂_eq_zero h

/-- A ray of `σ` maps to a ray of `σ₁ = pr₁(σ)`. -/
private lemma isRayOf_map_pr₁ {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} (hσ₁ : σ₁ = σ.map (sp.pr₁.baseChange ℝ))
    (h0 : ∀ v ∈ σ, sp.pr₂.baseChange ℝ v = 0) {ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hρ : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ) :
    PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
      (ρ.map (sp.pr₁.baseChange ℝ)) σ₁ := by
  obtain ⟨⟨m, hm, hρeq⟩, hrank⟩ := hρ
  have hι : ∀ y ∈ σ, N₁.subtype.baseChange ℝ (sp.pr₁.baseChange ℝ y) = y := fun y hy =>
    sp.baseChange_ι₁_pr₁_of_pr₂ (h0 y hy)
  have hσ₁mem : ∀ x ∈ σ₁, ∃ y ∈ σ, sp.pr₁.baseChange ℝ y = x := by
    intro x hx
    rw [hσ₁] at hx
    simpa [PointedCone.map, Submodule.mem_map] using hx
  have hpair : ∀ x : ℝ ⊗[ℤ] N₁, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁).flip x
      (N₁.subtype.dualMap.baseChange ℝ m) = pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip (N₁.subtype.baseChange ℝ x) m :=
    fun x => (pairing_dualMap_baseChange N₁.subtype x m).symm
  refine ⟨⟨N₁.subtype.dualMap.baseChange ℝ m, ?_, ?_⟩, ?_⟩
  · rw [MMP.dualConeBaseChange, _root_.PointedCone.mem_dual]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hσ₁mem x hx
    show 0 ≤ pairingBaseChange ℝ _ _ _
    rw [hpair, hι y hy]
    exact (_root_.PointedCone.mem_dual.1 hm) hy
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hyρ, rfl⟩ := Submodule.mem_map.1 hx
      have hy' : y ∈ (ρ : Set (ℝ ⊗[ℤ] N)) := hyρ
      rw [hρeq] at hy'
      refine ⟨?_, ?_⟩
      · rw [hσ₁]; exact Submodule.mem_map_of_mem hy'.1
      · show pairingBaseChange ℝ _ (sp.pr₁.baseChange ℝ y) _ = 0
        rw [hpair, hι y hy'.1]
        exact hy'.2
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y, hy, rfl⟩ := hσ₁mem x hx1
      have hx2' : pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁).flip
          (sp.pr₁.baseChange ℝ y) (N₁.subtype.dualMap.baseChange ℝ m) = 0 := hx2
      rw [hpair, hι y hy] at hx2'
      have : y ∈ (ρ : Set (ℝ ⊗[ℤ] N)) := by rw [hρeq]; exact ⟨hy, hx2'⟩
      exact Submodule.mem_map_of_mem this
  · have hρσ : (ρ : Set (ℝ ⊗[ℤ] N)) ⊆ σ := by rw [hρeq]; exact Set.inter_subset_left
    set S := Submodule.span ℝ (ρ : Set (ℝ ⊗[ℤ] N)) with hS
    set f := sp.pr₁.baseChange ℝ with hf
    have hker : S ≤ LinearMap.ker (sp.pr₂.baseChange ℝ) :=
      Submodule.span_le.2 (fun v hv => h0 v (hρσ hv))
    have h1 : Submodule.span ℝ (((ρ.map f : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))) :
        Set (ℝ ⊗[ℤ] N₁)) = S.map f := by
      rw [hS, Submodule.map_span]
      congr 1
    have hinj : Function.Injective (f.domRestrict S) := by
      intro a b hab
      apply Subtype.ext
      have ha := sp.eq_of_pr₂_eq_zero (hker a.2)
      have hb := sp.eq_of_pr₂_eq_zero (hker b.2)
      have hab' : f a = f b := hab
      rw [← ha, ← hb]
      exact congrArg _ hab'
    have h2 : S.map f = LinearMap.range (f.domRestrict S) := (LinearMap.range_domRestrict S f).symm
    show Module.finrank ℝ (Submodule.span ℝ (((ρ.map f : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))) :
        Set (ℝ ⊗[ℤ] N₁))) = 1
    rw [h1, h2, LinearMap.finrank_range_of_inj hinj]
    exact hrank

/-- **The toric boundary of a split cone.** For `σ₁ = pr₁(σ)` with `σ ⊆ (N₁)_ℝ`, the boundary of
`X_σ` is the preimage of the boundary of `X_{σ₁}` under the projection `X_σ ⟶ X_{σ₁}`. -/
private theorem boundary_support_eq {k : Type u} [Field k]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} (hσ₁ : PointedCone.IsRationalPolyhedral σ₁)
    (hσ₁s : (σ₁ : ConvexCone ℝ (ℝ ⊗[ℤ] N₁)).Salient)
    (hσ₁eq : σ₁ = σ.map (sp.pr₁.baseChange ℝ))
    (h0 : ∀ v ∈ σ, sp.pr₂.baseChange ℝ v = 0)
    (hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (σ₁ : Set (ℝ ⊗[ℤ] N₁))) :
    ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
        Set (TV k (σ : Set (ℝ ⊗[ℤ] N)))) =
      (Split.π₁ (k := k) sp hp₁).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
          σ₁).support : Set (TV k (σ₁ : Set (ℝ ⊗[ℤ] N₁)))) := by
  classical
  obtain ⟨m₁, hm₁, hray₁⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator
      (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁) hσ₁ hσ₁s
  have hm₀ : sp.pr₁.dualMap m₁ ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)) :=
    dualMap_mem_PM sp.pr₁ hp₁ hm₁
  rw [PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs hm₀ ?_,
    PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k)
    (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁) hσ₁ hσ₁s hm₁
    (fun ρ v hρ _ hhull => hray₁ ρ hρ v hhull)]
  · unfold Split.π₁ toricMorphism
    show _ = PrimeSpectrum.comap _ ⁻¹' _
    rw [PrimeSpectrum.preimage_comap_zeroLocus, Set.image_singleton]
    congr 2
    apply Subtype.ext
    simp [AddMonoidAlgebra.of'_apply]
  · intro ρ v hρ _ hhull
    have h1 := isRayOf_map_pr₁ sp hσ₁eq h0 hρ
    have h2 : ρ.map (sp.pr₁.baseChange ℝ) =
        _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (sp.pr₁ v)} := by
      rw [hhull]
      simp [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image,
        LinearMap.baseChange_tmul]
    exact hray₁ _ (h2 ▸ h1) _ h2

end Boundary

/-! ### Rational points -/

/-- A closed point of a scheme locally of finite type over an algebraically closed field is the
image of a section of the structure morphism. -/
private theorem exists_kPoint {k : Type u} [Field k] [IsAlgClosed k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s] (w : W) (hw : IsClosed ({w} : Set W)) :
    ∃ a : Spec (.of k) ⟶ W, a ≫ s = 𝟙 _ ∧ ∀ p, a.base p = w := by
  have hbij := ((MMP.closedPoints_of_locallyOfFiniteType_field k).1 s w).1 hw
  haveI : IsIso (s.residueFieldMap w) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI : IsIso ((Spec (.of k)).fromSpecResidueField (s w)) := Flat.isIso_of_surjective_of_mono _
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s w).symm
  haveI : IsIso (Spec.map (s.residueFieldMap w)) := inferInstance
  let ψ := Spec.map (s.residueFieldMap w) ≫ (Spec (.of k)).fromSpecResidueField (s w)
  haveI : IsIso ψ := inferInstance
  refine ⟨inv ψ ≫ W.fromSpecResidueField w, ?_, fun p => ?_⟩
  · rw [Category.assoc, hcomp]
    exact IsIso.inv_hom_id ψ
  · rw [Scheme.Hom.comp_base, TopCat.comp_app]
    exact Scheme.fromSpecResidueField_apply (x := w) _

private lemma preimage_comp_base {X Y Z : Scheme.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (S : Set Z) :
    (F ≫ G).base ⁻¹' S = F.base ⁻¹' (G.base ⁻¹' S) := rfl

/-! ### Zero loci -/

private lemma preimage_zeroLocus_singleton {X Y : Scheme.{u}} (g : X ⟶ Y) (a : Γ(Y, ⊤)) :
    g.base ⁻¹' (Y.zeroLocus {a} : Set Y) = X.zeroLocus {g.appTop a} := by
  ext x
  simp only [Set.mem_preimage, Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq]
  have h := Scheme.preimage_basicOpen g a
  have hx : x ∈ g ⁻¹ᵁ Y.basicOpen a ↔ x ∈ X.basicOpen (g.appTop a) := by rw [h]; exact Iff.rfl
  exact not_congr ((show g x ∈ Y.basicOpen a ↔ x ∈ g ⁻¹ᵁ Y.basicOpen a from Iff.rfl).trans hx)

private lemma zeroLocus_mul_isUnit {X : Scheme.{u}} {c : Γ(X, ⊤)} (hc : IsUnit c) (a : Γ(X, ⊤)) :
    X.zeroLocus {c * a} = X.zeroLocus {a} := by
  ext x
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq,
    Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hc, top_inf_eq]

/-! ### Assembling an snc chart -/

/-- An snc chart from set-theoretic data and smoothness of the coordinates. -/
private theorem isSNCChart_of_data {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} (hB : IsSNCPair sB D) {b : B} {V : Scheme.{u}}
    [IsAffine V] (q : V ⟶ B) [Etale q] (hV : AlgebraicGeometry.IsVariety k (q ≫ sB)) (b' : V)
    {r : ℕ} (z : Fin r → Γ(V, ⊤))
    (i : Fin r → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support})
    (hi : Function.Injective i) (hbase : q.base b' = b)
    (hsm : Smooth (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin r) ↦ z j.down))
    (hz0 : ∀ j, b' ∉ V.basicOpen (z j))
    (hsupp : ∀ j, q.base ⁻¹' ((i j).1.support : Set B) = V.zeroLocus {z j})
    (hD : q.base ⁻¹' (D.supp : Set B) = V.zeroLocus {∏ j, z j}) :
    IsSNCChart sB D b q b' z i := by
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  refine ⟨inferInstance, hV, inferInstance, hbase, hsm, ?_, hi, fun j => ?_, hD⟩
  · rw [Scheme.mem_zeroLocus_iff]
    rintro f ⟨j, rfl⟩
    exact hz0 j
  · refine comap_primeDivisor_eq_ofIdealTop (i j).1 q (z j) ?_ (hsupp j)
    haveI := hsm
    have := isRadical_span_coord (q ≫ sB)
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin r) ↦ z j.down)
      (AffineSpace.homOfVector_over _ _) (ULift.up j)
    rwa [AffineSpace.homOfVector_appTop_coord] at this

/-- Two ideal sheaves with reduced subschemes and the same support are equal. -/
private theorem eq_of_isReduced_of_support_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    [IsReduced I.subscheme] [IsReduced J.subscheme] (h : I.support = J.support) : I = J := by
  rw [Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme I I.support rfl,
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J J.support rfl, h]

end ChartNF

set_option maxHeartbeats 3200000 in
/-- **Normal form of toroidal charts.** Let `τ'` be the smooth cone generated by the first `r`
vectors of a basis `u` of `ℤ^n` and `s_l = χ^{u_l*}` on `X_{τ'}`. Given an étale `Q : V'' ⟶ B`
with a smooth `y : V'' ⟶ X_{τ'}` cutting out the components `D_{i_l}` and `D_B` by the `s_l ∘ y`,
`l ≤ r`, a cone `σ` with `φ_ℝ(σ) ⊆ τ'`, and étale `P : W'' ⟶ X ×_B V''`,
`C : W'' ⟶ X_σ ×_{X_{τ'}} V''` matching `D_X` with `∂X_σ`, the morphism `f` has a toroidal chart
at `x` with labelling `i`, lattice `N₁ = {m : ⟨u_l*, φ m⟩ = 0, l > r}`, cone `σ ⊆ (N₁)_ℝ` and
homomorphism `φ₁ = (⟨u_l*, φ⟩)_{l ≤ r}`. -/
@[mmp "lem_tsr_ak_chart_normal_form"]
public theorem exists_toroidalChart_of_smoothCone_pullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    {f : X ⟶ B} (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) [IsNormal X]
    (DX : Divisor X) {x : X} (hx : x ∈ closedPoints X)
    {n r : ℕ} (hr : r ≤ n) (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}))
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
    -- hypothesis (1): the étale map `Q` and the smooth map `y`
    {V'' : Scheme.{u}} (Q : V'' ⟶ B) (hQ : Etale Q)
    (hV'' : AlgebraicGeometry.IsVariety k (Q ≫ sB))
    (y : V'' ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) (hy : Smooth y)
    (hyk : y ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = Q ≫ sB)
    {v₀ : V''} (hv₀ : v₀ ∈ closedPoints V'')
    (hyv₀ : ∀ l : Fin r, v₀ ∈ V''.zeroLocus {y.appTop (s (Fin.castLE hr l))})
    (i : Fin r → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ f.base x ∈ E.support})
    (hi : Function.Injective i)
    (hQi : ∀ l : Fin r, Q.base ⁻¹' ((i l).1.support : Set B) =
      V''.zeroLocus {y.appTop (s (Fin.castLE hr l))})
    (hQD : Q.base ⁻¹' (DB.supp : Set B) =
      V''.zeroLocus {∏ l : Fin r, y.appTop (s (Fin.castLE hr l))})
    -- hypothesis (2): the toric data
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))
    (hφ : Function.Surjective (φ.baseChange ℚ))
    -- hypothesis (3): the étale maps `P` and `C`
    {W'' : Scheme.{u}} (P : W'' ⟶ pullback f Q) (hP : Etale P)
    {w'' : W''} (hw'' : w'' ∈ closedPoints W'')
    (hPx : (P ≫ pullback.fst f Q).base w'' = x) (hPv : (P ≫ pullback.snd f Q).base w'' = v₀)
    (hW'' : AlgebraicGeometry.IsVariety k (P ≫ pullback.snd f Q ≫ Q ≫ sB))
    (C : W'' ⟶ pullback
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hφσ) y) (hC : Etale C)
    (hCsnd : C ≫ pullback.snd _ _ = P ≫ pullback.snd f Q)
    (hCD : (P ≫ pullback.fst f Q).base ⁻¹' (DX.supp : Set X) =
      (C ≫ pullback.fst _ _).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
          Set _))
    -- the lattice `N₁` and the homomorphism `φ₁` of the new chart
    (N₁ : Submodule ℤ N) (hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin n, r ≤ (l : ℕ) → u.dualBasis l (φ m) = 0)
    (φ₁ : N₁ →ₗ[ℤ] (Fin r → ℤ))
    (hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hr l) (φ m)) :
    ∃ (V : Scheme.{u}) (q : V ⟶ B) (b' : V) (z : Fin r → Γ(V, ⊤)),
      IsSNCChart sB DB (f.base x) q b' z i ∧
      ∃ (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))
        (hσ₁ : Set.MapsTo (φ₁.baseChange ℝ) (σ₁ : Set (ℝ ⊗[ℤ] N₁))
          {v | ∀ j : Fin r, 0 ≤ pairingBaseChange ℝ
            (LinearMap.id : Module.Dual ℤ (Fin r → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ)).flip v
            (1 ⊗ₜ LinearMap.proj j)}),
        σ₁.map (N₁.subtype.baseChange ℝ) = σ ∧
        PointedCone.IsRationalPolyhedral σ₁ ∧ (σ₁ : ConvexCone ℝ (ℝ ⊗[ℤ] N₁)).Salient ∧
        Function.Surjective (φ₁.baseChange ℚ) ∧
        ∃ (W : Scheme.{u}) (p : W ⟶ pullback f q) (w : W)
          (cc : W ⟶ pullback
            (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ₁ φ₁.dualMap
                (fun _ _ => rfl) hσ₁ ≫
              AffineSpace.homOfVector
                (Spec.map (CommRingCat.ofHom (algebraMap k _)))
                (fun j : ULift.{u} (Fin r) =>
                  (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
                    classical
                    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
                    rw [AddMonoidAlgebra.coeff_single]
                    refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
                    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
                    exact fun _ hu => hu j.down⟩))
            (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin r) ↦ z j.down)),
          Etale p ∧ (p ≫ pullback.fst f q).base w = x ∧
          (p ≫ pullback.snd f q).base w = b' ∧
          AlgebraicGeometry.IsVariety k (p ≫ pullback.snd f q ≫ q ≫ sB) ∧
          Etale cc ∧ cc ≫ pullback.snd _ _ = p ≫ pullback.snd f q ∧
          (p ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X) =
            (cc ≫ pullback.fst _ _).base ⁻¹'
              ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
                σ₁).support : Set _) := by
  classical
  subst hτ'
  haveI hLN : IsLocallyNoetherian B := by
    haveI := hB.isVariety.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian sB
  obtain ⟨N₂, _, _, _, sp, φ₂, hinj, hidx, hrel⟩ := ChartNF.exists_split_data u φ hφ N₁ hN₁
  have hrel' : φ₂ ∘ₗ sp.pr₂ = ChartNF.PrJ (r := r) u ∘ₗ φ :=
    LinearMap.ext fun m => hrel m
  have h0 : ∀ v ∈ σ, sp.pr₂.baseChange ℝ v = 0 := by
    intro v hv
    refine ChartNF.Split.pr₂_eq_zero_of sp φ₂ hinj _ hrel' ?_
    rw [LinearMap.baseChange_comp]
    exact ChartNF.Pr_baseChange_zero u (hφσ hv)
  obtain ⟨σ₁, hσ₁eq, hσ₁map, hσ₁rp, hσ₁sal⟩ := ChartNF.Split.exists_cone sp hσ hσs h0
  have h₁ : Set.MapsTo (N₁.subtype.baseChange ℝ) (σ₁ : Set (ℝ ⊗[ℤ] N₁))
      (σ : Set (ℝ ⊗[ℤ] N)) := by
    intro x hx
    rw [← hσ₁map]
    exact Submodule.mem_map_of_mem hx
  have hp₁ : Set.MapsTo (sp.pr₁.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (σ₁ : Set (ℝ ⊗[ℤ] N₁)) := by
    intro v hv
    rw [hσ₁eq]
    exact Submodule.mem_map_of_mem hv
  have hp₂ : Set.MapsTo (sp.pr₂.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      ({0} : Set (ℝ ⊗[ℤ] N₂)) := fun v hv => h0 v hv
  have hφσ' : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (ChartNF.tauSet u r) := hφσ
  have hφ₁σ := ChartNF.mapsTo_orthant_σ₁ u hr φ φ₁ hφ₁ hφσ' (fun x hx => h₁ hx)
  have hsurj := ChartNF.surjective_φ₁ u hr sp φ hφ φ₁ hφ₁ φ₂ hinj hrel
  haveI hΘ : Etale (ChartNF.thetaMor (r := r) k φ₂) := ChartNF.etale_thetaMor φ₂ hinj hidx
  let Θ := ChartNF.thetaMor (r := r) k φ₂
  let κ := ChartNF.kappaMor (r := r) u k
  let g := y ≫ κ
  let e₀ : pullback Θ g ⟶ V'' := pullback.snd Θ g
  let t₁ := pullback.fst Θ g
  haveI he₀ : Etale e₀ := MorphismProperty.of_isPullback (IsPullback.of_hasPullback Θ g) hΘ
  haveI hlft : LocallyOfFiniteType (P ≫ pullback.snd f Q ≫ Q ≫ sB) := hW''.toLocallyOfFiniteType
  obtain ⟨a, ha, haw⟩ := ChartNF.exists_kPoint (P ≫ pullback.snd f Q ≫ Q ≫ sB) w'' hw''
  obtain ⟨p₀⟩ : Nonempty (Spec (.of k)) := inferInstance
  have hΦκ := ChartNF.XΦ_kappa (k := k) u sp φ hp₂ hφσ' φ₂ hrel
  have hcondb : (a ≫ C ≫ pullback.fst _ _ ≫ ChartNF.Split.π₂ sp hp₂) ≫ Θ =
      (a ≫ C ≫ pullback.snd _ _) ≫ g := by
    simp only [Category.assoc]
    rw [← hΦκ, ← Category.assoc (pullback.fst _ _), pullback.condition]
    simp only [g, κ, Category.assoc]
  let b : Spec (.of k) ⟶ pullback Θ g :=
    pullback.lift (a ≫ C ≫ pullback.fst _ _ ≫ ChartNF.Split.π₂ sp hp₂) (a ≫ C ≫ pullback.snd _ _)
      hcondb
  let v₁ := b.base p₀
  have hv₁ : e₀.base v₁ = v₀ := by
    have h1 : b ≫ e₀ = a ≫ C ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
    have h2 : e₀.base v₁ = (a ≫ C ≫ pullback.snd _ _).base p₀ := by
      rw [← h1]; rfl
    rw [h2, ← hPv]
    show (C ≫ pullback.snd _ _).base (a.base p₀) = _
    rw [haw p₀, hCsnd]
  have hunit : ∀ j : Fin r, IsUnit (ChartNF.ev t₁ (ChartNF.gam u hr sp φ j)
      (ChartNF.mem_PM_zero _)) := fun j => ChartNF.isUnit_ev_zero t₁ _
  let ε₁ : Fin r → Γ(pullback Θ g, ⊤)ˣ := fun j => (hunit j).unit⁻¹
  have hε₁ : ∀ j, (ε₁ j : Γ(pullback Θ g, ⊤)) * ChartNF.ev t₁ (ChartNF.gam u hr sp φ j)
      (ChartNF.mem_PM_zero _) = 1 := fun j => by
    simp only [ε₁]
    exact (hunit j).unit.inv_mul
  let sV₁ : pullback Θ g ⟶ Spec (.of k) := e₀ ≫ Q ≫ sB
  let hmor : pullback Θ g ⟶ 𝔸(ULift.{u} (Fin r); Spec (.of k)) :=
    AffineSpace.homOfVector sV₁ (fun j : ULift.{u} (Fin r) =>
      e₀.appTop (y.appTop (s (Fin.castLE hr j.down))))
  have hyk' : y ≫ ChartNF.strT k (ChartNF.tauSet u r) = Q ≫ sB := hyk
  have hs' : ∀ l, s l = ChartNF.tauCoord u r k l := hs
  haveI hsm₁ : Smooth hmor :=
    ChartNF.smooth_homOfVector_comp u r hr y hy (Q ≫ sB) hyk' e₀ s hs'
  have hzloc : ∀ j : Fin r, v₁ ∈ (pullback Θ g).zeroLocus
      {e₀.appTop (y.appTop (s (Fin.castLE hr j)))} := fun j => by
    have h2 : e₀.base v₁ ∈ (V''.zeroLocus {y.appTop (s (Fin.castLE hr j))} : Set V'') := by
      rw [hv₁]; exact hyv₀ j
    have h3 : v₁ ∈ e₀.base ⁻¹' (V''.zeroLocus {y.appTop (s (Fin.castLE hr j))} : Set V'') := h2
    rwa [ChartNF.preimage_zeroLocus_singleton] at h3
  have hz₀ : ∀ j : ULift.{u} (Fin r), v₁ ∉ (pullback Θ g).basicOpen
      (hmor.appTop (AffineSpace.coord (Spec (.of k)) j)) := fun j => by
    rw [AffineSpace.homOfVector_appTop_coord]
    exact ((Scheme.mem_zeroLocus_iff _ _ _).1 (hzloc j.down)) _ rfl
  obtain ⟨U, hv₁U, hsmU⟩ := exists_smooth_homOfVector_units_mul hmor v₁ hz₀
    (fun j => ε₁ j.down)
  haveI hsmτ : Smooth (ChartNF.strT k (ChartNF.tauSet u r)) := by
    have := ChartNF.smooth_tauToA u r k hr
    rw [← AffineSpace.homOfVector_over (ChartNF.strT k (ChartNF.tauSet u r))
      (fun j : ULift.{u} (Fin r) => ChartNF.tauCoord u r k (Fin.castLE hr j.down))]
    infer_instance
  haveI hsmQ : Smooth (Q ≫ sB) := by rw [← hyk']; haveI := hy; infer_instance
  haveI hnSpec : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal V'' := isNormal_of_smooth (Q ≫ sB)
  haveI : IsNormal (pullback Θ g) := isNormal_of_etale e₀
  haveI : LocallyOfFiniteType sV₁ := by haveI : Smooth sV₁ := inferInstance; infer_instance
  obtain ⟨O, hOaff, hvO, hOU, hOvar, hOnorm⟩ :=
    ChartNF.exists_affine_integral_open sV₁ v₁ (U : Set _) U.isOpen hv₁U
  haveI : IsAffine (Scheme.Opens.toScheme O) := hOaff
  let ι := Scheme.Opens.ι O
  let ρ : Scheme.Opens.toScheme O ⟶ V'' := ι ≫ e₀
  let q : Scheme.Opens.toScheme O ⟶ B := ρ ≫ Q
  let b' : Scheme.Opens.toScheme O := ⟨v₁, hvO⟩
  have hρb : ρ.base b' = v₀ := hv₁
  haveI hρe : Etale ρ := inferInstance
  haveI hqe : Etale q := inferInstance
  have hqs : q ≫ sB = ι ≫ sV₁ := by simp [q, ρ, sV₁]
  have hVq : AlgebraicGeometry.IsVariety k (q ≫ sB) := by rw [hqs]; exact hOvar
  have hbase : q.base b' = f.base x := by
    have hPx' : (pullback.fst f Q).base (P.base w'') = x := hPx
    have hPv' : (pullback.snd f Q).base (P.base w'') = v₀ := hPv
    have h1 : f.base x = Q.base v₀ := by
      rw [← hPx', ← hPv']
      exact congrArg (fun F => F.base (P.base w'')) (pullback.condition (f := f) (g := Q))
    rw [h1, ← hρb]
    rfl
  let εV : Fin r → Γ(Scheme.Opens.toScheme O, ⊤)ˣ := fun j => Units.map ι.appTop.hom (ε₁ j)
  let aV : Fin r → Γ(Scheme.Opens.toScheme O, ⊤) := fun l =>
    ρ.appTop (y.appTop (s (Fin.castLE hr l)))
  let zV : Fin r → Γ(Scheme.Opens.toScheme O, ⊤) := fun j =>
    (εV j : Γ(Scheme.Opens.toScheme O, ⊤)) * aV j
  have hsmV : Smooth (AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin r) => zV j.down)) := by
    have hle : O ≤ U := hOU
    have h1 : Scheme.homOfLE (pullback Θ g) hle ≫ U.ι = ι := Scheme.homOfLE_ι _ _
    have h2 : AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin r) => zV j.down) =
        Scheme.homOfLE (pullback Θ g) hle ≫ (U.ι ≫ AffineSpace.homOfVector (hmor ≫
          (𝔸(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k))) (fun i : ULift.{u} (Fin r) =>
          (ε₁ i.down : Γ(pullback Θ g, ⊤)) *
            hmor.appTop (AffineSpace.coord (Spec (.of k)) i))) := by
      rw [← Category.assoc, h1, AffineSpace.comp_homOfVector]
      have hh : hmor ≫ (𝔸(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k)) = sV₁ :=
        AffineSpace.homOfVector_over _ _
      congr 1
      · rw [hh, hqs]
      · funext j
        show (εV j.down : Γ(Scheme.Opens.toScheme O, ⊤)) * aV j.down =
          ι.appTop ((ε₁ j.down : Γ(pullback Θ g, ⊤)) *
            hmor.appTop (AffineSpace.coord (Spec (.of k)) j))
        rw [map_mul, AffineSpace.homOfVector_appTop_coord]
        rfl
    rw [h2]
    haveI := hsmU
    infer_instance
  have hzl : ∀ j : Fin r, b' ∈ (Scheme.Opens.toScheme O).zeroLocus {aV j} := fun j => by
    have h2 : ρ.base b' ∈ (V''.zeroLocus {y.appTop (s (Fin.castLE hr j))} : Set V'') := by
      rw [hρb]; exact hyv₀ j
    have h3 : b' ∈ ρ.base ⁻¹' (V''.zeroLocus {y.appTop (s (Fin.castLE hr j))} : Set V'') := h2
    rwa [ChartNF.preimage_zeroLocus_singleton] at h3
  have hz0 : ∀ j, b' ∉ (Scheme.Opens.toScheme O).basicOpen (zV j) := fun j => by
    have h := hzl j
    rw [← ChartNF.zeroLocus_mul_isUnit (εV j).isUnit] at h
    exact ((Scheme.mem_zeroLocus_iff _ _ _).1 h) _ rfl
  have hsupp : ∀ j : Fin r, q.base ⁻¹' ((i j).1.support : Set B) =
      (Scheme.Opens.toScheme O).zeroLocus {zV j} := fun j => by
    have e1 : q.base ⁻¹' ((i j).1.support : Set B) =
        ρ.base ⁻¹' (Q.base ⁻¹' ((i j).1.support : Set B)) := rfl
    rw [e1, hQi j, ChartNF.preimage_zeroLocus_singleton]
    exact (ChartNF.zeroLocus_mul_isUnit (εV j).isUnit (aV j)).symm
  have hD : q.base ⁻¹' (DB.supp : Set B) =
      (Scheme.Opens.toScheme O).zeroLocus {∏ j, zV j} := by
    have e1 : q.base ⁻¹' (DB.supp : Set B) = ρ.base ⁻¹' (Q.base ⁻¹' (DB.supp : Set B)) := rfl
    rw [e1, hQD, ChartNF.preimage_zeroLocus_singleton]
    have h1 : ∏ j, zV j = (∏ j, (εV j : Γ(Scheme.Opens.toScheme O, ⊤))) * ∏ j, aV j :=
      Finset.prod_mul_distrib
    have h2 : ρ.appTop (∏ l : Fin r, y.appTop (s (Fin.castLE hr l))) = ∏ j, aV j := by
      simp only [map_prod, aV]
    rw [h1, ChartNF.zeroLocus_mul_isUnit
      (IsUnit.prod_iff.2 fun j _ => (εV j).isUnit) _, h2]
  have hchart : IsSNCChart sB DB (f.base x) q b' zV i :=
    ChartNF.isSNCChart_of_data hB q hVq b' zV i hi hbase hsmV hz0 hsupp hD
  have hε : ∀ j : Fin r, (εV j : Γ(Scheme.Opens.toScheme O, ⊤)) *
      ChartNF.ev (ι ≫ t₁) (ChartNF.gam u hr sp φ j) (ChartNF.mem_PM_zero _) = 1 := fun j => by
    rw [ChartNF.ev_comp]
    have e : (εV j : Γ(Scheme.Opens.toScheme O, ⊤)) = ι.appTop (ε₁ j : Γ(pullback Θ g, ⊤)) := rfl
    rw [e, ← map_mul, hε₁ j, map_one]
  have hy₃ : (ρ ≫ y) ≫ ChartNF.strT k (ChartNF.tauSet u r) = q ≫ sB := by
    rw [Category.assoc, hyk', ← Category.assoc]
  have htt : (ι ≫ t₁) ≫ Θ = (ρ ≫ y) ≫ κ := by
    have hcond : t₁ ≫ Θ = e₀ ≫ g := pullback.condition
    calc (ι ≫ t₁) ≫ Θ = ι ≫ (t₁ ≫ Θ) := Category.assoc _ _ _
      _ = ι ≫ (e₀ ≫ g) := by rw [hcond]
      _ = (ρ ≫ y) ≫ κ := by simp [ρ, g]
  obtain ⟨jj, hjj, hj1, hj2, hjj4⟩ := ChartNF.exists_twist_openImmersion u hr sp φ φ₁ h₁ hp₁ hp₂
    hφσ' hφ₁σ hφ₁ hN₁ φ₂ hinj hidx hrel (q ≫ sB) (ρ ≫ y) (ι ≫ t₁)
    (fun j => (εV j : Γ(Scheme.Opens.toScheme O, ⊤))) hε hy₃ htt
  have hzz : ∀ j : Fin r, (εV j : Γ(Scheme.Opens.toScheme O, ⊤)) *
      ChartNF.ev (ρ ≫ y) (u.dualBasis (Fin.castLE hr j)) (ChartNF.dualBasis_mem_PM u r _) =
      zV j := fun j => by
    have e : ChartNF.ev y (u.dualBasis (Fin.castLE hr j)) (ChartNF.dualBasis_mem_PM u r _) =
        y.appTop (s (Fin.castLE hr j)) := by rw [hs']; rfl
    rw [ChartNF.ev_comp, e]
  let zV' : Fin r → Γ(Scheme.Opens.toScheme O, ⊤) := fun j =>
    (εV j : Γ(Scheme.Opens.toScheme O, ⊤)) *
      ChartNF.ev (ρ ≫ y) (u.dualBasis (Fin.castLE hr j)) (ChartNF.dualBasis_mem_PM u r _)
  have hzV' : zV' = zV := funext fun j => hzz j
  have hchart' : IsSNCChart sB DB (f.base x) q b' zV' i := by rw [hzV']; exact hchart
  let Φ := ChartNF.XΦ (k := k) u φ hφσ'
  let sW : W'' ⟶ V'' := C ≫ pullback.snd Φ y
  let C' := ChartNF.bcMap' Φ y ρ C sW rfl
  let p'' := ChartNF.bcMap' f Q ρ P sW hCsnd.symm
  haveI hC' : Etale C' := ChartNF.etale_bcMap' Φ y ρ C sW rfl
  haveI hp'' : Etale p'' := ChartNF.etale_bcMap' f Q ρ P sW hCsnd.symm
  have hOO : ∀ p : Spec (.of k), b.base p ∈ (O : Set _) := fun p => by
    rw [Subsingleton.elim p p₀]; exact hvO
  let bO : Spec (.of k) ⟶ Scheme.Opens.toScheme O :=
    IsOpenImmersion.lift ι b (by rintro _ ⟨p, rfl⟩; exact ⟨⟨_, hOO p⟩, rfl⟩)
  have hbO : bO ≫ ι = b := IsOpenImmersion.lift_fac _ _ _
  have hu₁ : a ≫ sW = bO ≫ ρ := by
    have h1 : b ≫ e₀ = a ≫ C ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
    simp only [sW, ρ, ← Category.assoc, hbO]
    exact h1.symm
  let u₁ : Spec (.of k) ⟶ pullback sW ρ := pullback.lift a bO hu₁
  have e1 : u₁ ≫ pullback.fst sW ρ = a := pullback.lift_fst _ _ _
  have e2 : u₁ ≫ pullback.snd sW ρ = bO := pullback.lift_snd _ _ _
  have e3 : b ≫ t₁ = a ≫ C ≫ pullback.fst Φ y ≫ ChartNF.Split.π₂ sp hp₂ := pullback.lift_fst _ _ _
  have hcondt : (u₁ ≫ C') ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₂ sp hp₂ =
      (u₁ ≫ C') ≫ pullback.snd Φ (ρ ≫ y) ≫ (ι ≫ t₁) := by
    simp only [Category.assoc, C', ChartNF.bcMap'_fst_assoc, ChartNF.bcMap'_snd_assoc]
    rw [reassoc_of% e1, reassoc_of% e2, ← Category.assoc bO ι t₁, hbO, e3]
  obtain ⟨ζ, hζ⟩ := hjj4 (u₁ ≫ C') hcondt
  let ω : Spec (.of k) ⟶ pullback C' jj := pullback.lift u₁ ζ hζ.symm
  have hω1 : ω ≫ pullback.fst C' jj = u₁ := pullback.lift_fst _ _ _
  let p : pullback C' jj ⟶ pullback f q := pullback.fst C' jj ≫ p''
  let cc := pullback.snd C' jj
  haveI : Etale p := inferInstance
  haveI : Etale cc := inferInstance
  haveI : Etale (pullback.fst f q) := inferInstance
  haveI hWn : IsNormal (pullback C' jj) := isNormal_of_etale (p ≫ pullback.fst f q)
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType (p ≫ pullback.snd f q ≫ q ≫ sB) := by
    haveI := hVq.toLocallyOfFiniteType
    infer_instance
  obtain ⟨O₂, hO₂aff, hwO₂, -, hO₂var, -⟩ := ChartNF.exists_affine_integral_open
    (p ≫ pullback.snd f q ≫ q ≫ sB) (ω.base p₀) Set.univ isOpen_univ trivial
  have hp''fst : p'' ≫ pullback.fst f q = pullback.fst sW ρ ≫ P ≫ pullback.fst f Q :=
    ChartNF.bcMap'_fst f Q ρ P sW hCsnd.symm
  have hp''snd : p'' ≫ pullback.snd f q = pullback.snd sW ρ :=
    ChartNF.bcMap'_snd f Q ρ P sW hCsnd.symm
  have hC'fst : C' ≫ pullback.fst Φ (ρ ≫ y) = pullback.fst sW ρ ≫ C ≫ pullback.fst Φ y :=
    ChartNF.bcMap'_fst Φ y ρ C sW rfl
  have hC'snd : C' ≫ pullback.snd Φ (ρ ≫ y) = pullback.snd sW ρ :=
    ChartNF.bcMap'_snd Φ y ρ C sW rfl
  have hW1 : ω ≫ (pullback.fst C' jj ≫ p'' ≫ pullback.fst f q) = a ≫ P ≫ pullback.fst f Q := by
    rw [← Category.assoc, hω1, hp''fst, reassoc_of% e1]
  have hW3 : ω ≫ (pullback.fst C' jj ≫ p'' ≫ pullback.snd f q) = bO := by
    rw [← Category.assoc, hω1, hp''snd, e2]
  have hbOb : bO.base p₀ = b' := by
    apply Subtype.ext
    have h1 : (bO ≫ ι).base p₀ = b.base p₀ := by rw [hbO]
    exact h1
  let zmorT : Scheme.Opens.toScheme O ⟶ 𝔸(ULift.{u} (Fin r); Spec (.of k)) :=
    AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin r) ↦ zV' j.down
  have hj1' : jj ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁ =
      pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT := hj1
  have hj2' : jj ≫ pullback.snd Φ (ρ ≫ y) = pullback.snd (ChartNF.Phi1 φ₁ hφ₁σ) zmorT := hj2
  have hcond : pullback.fst C' jj ≫ C' = pullback.snd C' jj ≫ jj := pullback.condition
  have h6 : cc ≫ pullback.snd (ChartNF.Phi1 φ₁ hφ₁σ) zmorT = p ≫ pullback.snd f q := by
    have s1 : pullback.snd C' jj ≫ pullback.snd (ChartNF.Phi1 φ₁ hφ₁σ) zmorT =
        pullback.snd C' jj ≫ jj ≫ pullback.snd Φ (ρ ≫ y) :=
      congrArg (fun F => pullback.snd C' jj ≫ F) hj2'.symm
    have s2 : (pullback.fst C' jj ≫ C') ≫ pullback.snd Φ (ρ ≫ y) =
        (pullback.snd C' jj ≫ jj) ≫ pullback.snd Φ (ρ ≫ y) :=
      congrArg (fun F => F ≫ pullback.snd Φ (ρ ≫ y)) hcond
    have s3 : pullback.fst C' jj ≫ p'' ≫ pullback.snd f q = pullback.fst C' jj ≫ pullback.snd sW ρ :=
      congrArg (fun F => pullback.fst C' jj ≫ F) hp''snd
    have s4 : pullback.fst C' jj ≫ C' ≫ pullback.snd Φ (ρ ≫ y) =
        pullback.fst C' jj ≫ pullback.snd sW ρ :=
      congrArg (fun F => pullback.fst C' jj ≫ F) hC'snd
    show pullback.snd C' jj ≫ _ = (pullback.fst C' jj ≫ p'') ≫ _
    simp only [Category.assoc] at s2 s3 s4 ⊢
    exact s1.trans (s2.symm.trans (s4.trans s3.symm))
  have h7 : cc ≫ pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT =
      pullback.fst C' jj ≫ pullback.fst sW ρ ≫ C ≫ pullback.fst Φ y ≫ ChartNF.Split.π₁ sp hp₁ := by
    have s1 : pullback.snd C' jj ≫ pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT =
        pullback.snd C' jj ≫ jj ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁ :=
      congrArg (fun F => pullback.snd C' jj ≫ F) hj1'.symm
    have s2 : (pullback.fst C' jj ≫ C') ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁ =
        (pullback.snd C' jj ≫ jj) ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁ :=
      congrArg (fun F => F ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁) hcond
    have s4 : pullback.fst C' jj ≫ C' ≫ pullback.fst Φ (ρ ≫ y) ≫ ChartNF.Split.π₁ sp hp₁ =
        pullback.fst C' jj ≫ pullback.fst sW ρ ≫ C ≫ pullback.fst Φ y ≫ ChartNF.Split.π₁ sp hp₁ :=
      by rw [reassoc_of% hC'fst]
    show pullback.snd C' jj ≫ _ = _
    simp only [Category.assoc] at s2 s4 ⊢
    exact s1.trans (s2.symm.trans s4)
  refine ⟨_, q, b', zV', hchart', σ₁, hφ₁σ, hσ₁map, hσ₁rp, hσ₁sal, hsurj,
    Scheme.Opens.toScheme O₂, Scheme.Opens.ι O₂ ≫ p, ⟨ω.base p₀, hwO₂⟩,
    Scheme.Opens.ι O₂ ≫ cc, inferInstance, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · show (pullback.fst C' jj ≫ p'' ≫ pullback.fst f q).base (ω.base p₀) = x
    calc (pullback.fst C' jj ≫ p'' ≫ pullback.fst f q).base (ω.base p₀)
        = (ω ≫ (pullback.fst C' jj ≫ p'' ≫ pullback.fst f q)).base p₀ := rfl
      _ = (a ≫ P ≫ pullback.fst f Q).base p₀ := by rw [hW1]
      _ = (P ≫ pullback.fst f Q).base (a.base p₀) := rfl
      _ = x := by rw [haw p₀]; exact hPx
  · show (pullback.fst C' jj ≫ p'' ≫ pullback.snd f q).base (ω.base p₀) = b'
    calc (pullback.fst C' jj ≫ p'' ≫ pullback.snd f q).base (ω.base p₀)
        = (ω ≫ (pullback.fst C' jj ≫ p'' ≫ pullback.snd f q)).base p₀ := rfl
      _ = bO.base p₀ := by rw [hW3]
      _ = b' := hbOb
  · have := hO₂var
    simpa [Category.assoc] using this
  · haveI : Etale cc := inferInstance
    exact MorphismProperty.comp_mem _ _ _ inferInstance this
  · show Scheme.Opens.ι O₂ ≫ cc ≫ pullback.snd _ _ = Scheme.Opens.ι O₂ ≫ p ≫ pullback.snd f q
    congr 1
  · have hbd := ChartNF.boundary_support_eq (k := k) sp hσ hσs hσ₁rp hσ₁sal hσ₁eq h0 hp₁
    let G : Scheme.Opens.toScheme O₂ ⟶ W'' :=
      Scheme.Opens.ι O₂ ≫ pullback.fst C' jj ≫ pullback.fst sW ρ
    have hL : (Scheme.Opens.ι O₂ ≫ p) ≫ pullback.fst f q = G ≫ P ≫ pullback.fst f Q := by
      simp only [G, p, Category.assoc]
      rw [hp''fst]
    have hR : (Scheme.Opens.ι O₂ ≫ cc) ≫ pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT =
        (G ≫ C ≫ pullback.fst Φ y) ≫ ChartNF.Split.π₁ sp hp₁ := by
      simp only [G, Category.assoc]
      rw [h7]
    show ((Scheme.Opens.ι O₂ ≫ p) ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X) =
      ((Scheme.Opens.ι O₂ ≫ cc) ≫ pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
          σ₁).support : Set _)
    have e1 : ((Scheme.Opens.ι O₂ ≫ p) ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X) =
        G.base ⁻¹' ((P ≫ pullback.fst f Q).base ⁻¹' (DX.supp : Set X)) := by rw [hL]; rfl
    have e2 : ((Scheme.Opens.ι O₂ ≫ cc) ≫ pullback.fst (ChartNF.Phi1 φ₁ hφ₁σ) zmorT).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
          σ₁).support : Set _) = G.base ⁻¹' ((C ≫ pullback.fst Φ y).base ⁻¹'
        ((ChartNF.Split.π₁ sp hp₁).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁)
          σ₁).support : Set _))) := by rw [hR]; rfl
    refine e1.trans ((congrArg (fun T => G.base ⁻¹' T) hCD).trans ?_)
    refine Eq.trans (congrArg (fun T => G.base ⁻¹' ((C ≫ pullback.fst Φ y).base ⁻¹' T)) hbd) ?_
    exact e2.symm

end MMP
