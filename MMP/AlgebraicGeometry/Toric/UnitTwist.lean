module
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial
public import MMP.RingTheory.Etale.MonicUnitDerivative
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-!
# Twisting a toric chart by units

Let `K` be a field of characteristic zero, `N` a lattice with dual lattice `M`, `σ ⊆ N_ℝ` a cone
with toric monoid `P_σ = σ^∨ ∩ M` and affine toric variety `X_σ = Spec K[P_σ]`, and
`φ : N → ℤ^k` a homomorphism with `φ_ℝ(σ) ⊆ ℝ^k_{≥0}` and `φ ⊗ ℚ` surjective. Writing `e_j^*` for
the coordinate functionals on `ℤ^k` and `t_j` for the coordinates of `𝔸^k`, the toric morphism
`X_φ : X_σ → 𝔸^k` satisfies `X_φ^* t_j = χ^{φ^* e_j^*}`. Let `V` be a normal affine variety,
`v ∈ V` a closed point, and `ζ, ζ' : V → 𝔸^k` morphisms with `ζ'^* t_j = u_j ζ^* t_j` for units
`u_j ∈ 𝒪(V)^×`. Then, after an étale base change `e : V₁ → V` through a point over `v`, the two
fibre products `X_σ ×_{𝔸^k, ζ e} V₁` and `X_σ ×_{𝔸^k, ζ' e} V₁` are isomorphic over `V₁`, by an
isomorphism matching the preimages of the toric boundary `∂X_σ`.

The étale map `e` adjoins roots of the `u_j`, so that each `u_j` is `λ(φ^* e_j^*)` for a character
`λ : M → 𝒪(V₁)^×`. The automorphism `χ^p ⊗ 1 ↦ χ^p ⊗ λ(p)` of `K[P_σ] ⊗ 𝒪(V₁)` then identifies
the two fibre products, and it multiplies an interior monomial cutting out `∂X_σ` by a unit.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_etale_iso_pullback_of_eq_units_mul`: after an étale
  base change `e : V₁ → V`, the fibre products of `X_φ` along `ζ e` and along `ζ' e` are isomorphic
  over `V₁` by an isomorphism matching the preimages of the toric boundary `∂X_σ`.

## Implementation notes

The base field `K` is arbitrary of characteristic zero, and `N_ℝ` is replaced by the base change
`𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`; the lattices are a finite free `ℤ`-module `N` and a
module `M` paired with it perfectly by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`.

The dual vectors `φ^* e_j^* ∈ M` are supplied as a family `μ : Fin k → M` with
`p (μ j) n = φ n j`; for `M = Module.Dual ℤ N` and `p = LinearMap.id` one takes
`μ j = LinearMap.proj j ∘ₗ φ`. Since `⟨φ^* e_j^*, u⟩ = (φ_𝕜 u)_j`, the condition
`φ_𝕜(σ) ⊆ 𝕜^k_{≥0}` is that every `μ j` lies in `P_σ = toricMonoid 𝕜 p σ`.

The affine space `𝔸^k` is Mathlib's `𝔸(ULift (Fin k); Spec K)`, whose coordinates are indexed
by `ULift (Fin k)` to live in the universe of `V` and `X_σ`. A morphism `z : V → 𝔸^k` over `K` is
`AffineSpace.homOfVector` of its coordinate functions `z_j = z^* t_j ∈ Γ(V, ⊤)`. The toric
morphism `X_φ` is the morphism `X_σ → 𝔸^k` over `K` with coordinates `χ^{φ^* e_j^*}`; this is
the toric morphism `toricMorphism` to `X_{𝕜^k_{≥0}}` followed by the identification
`X_{𝕜^k_{≥0}} = Spec K[ℕ^k] ≅ 𝔸^k`. It is passed as `Xφ` together with the equation `hXφ`
defining it.

The structure morphism of `V₁` is `e ≫ sV`, for `sV : V ⟶ Spec K` that of `V`, the fibre products
are Mathlib's `pullback`, an isomorphism of `V₁`-schemes commutes with the second projections, and
`∂X_σ ×_{𝔸^k} V₁` is the preimage of the support of `toricBoundary K 𝕜 p σ` under the first
projection.

The isomorphism is built without forming the tensor product `K[P_σ] ⊗ 𝒪(V₁)`. A morphism into
`X_σ = Spec K[P_σ]` is a ring homomorphism `K[P_σ] → Γ(-, ⊤)`, and the twist of such a
homomorphism `r` by a character `c` is `χ^m ↦ r(χ^m) c(m)`; the twisted first projection
`X_σ ×_{ζ e} V₁ → X_σ` together with the second projection `X_σ ×_{ζ e} V₁ → V₁` is a morphism of
fibre products over `V₁`, and twisting by `c⁻¹` inverts it.

The character `λ` comes from a Smith normal form of the inclusion into `M` of the sublattice
spanned by the `μ j`: the map `e` factors through a normal scheme `W`, an iterated finite étale
extension of `V` adjoining roots of products of the units `u_j`, and `V₁` is an affine integral
open neighbourhood in `W` of a closed point over `v`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11]
* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*][KKMS73]
-/

open CategoryTheory Limits TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u

namespace TorusTwist

/-! ### Twisting ring homomorphisms out of `K[P]` by a character -/

section Twist

variable {K : Type*} [CommRing K] {M : Type*} [AddCommMonoid M] (Pm : AddSubmonoid M)

private lemma mapDomain_mem (x : AddMonoidAlgebra K Pm) :
    AddMonoidAlgebra.mapDomainAlgHom K K Pm.subtype x ∈ supportedSubalgebra K Pm := by
  classical
  show _ ∈ AddMonoidAlgebra.supported K K (Pm : Set M)
  rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  intro m hm
  have := Finsupp.mapDomain_support (f := Pm.subtype) (s := x.coeff) (Finset.mem_coe.1 hm)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 this
  exact a.2

/-- The monoid algebra of `Pm` maps into `K[Pm] ⊆ K[M]`. -/
private noncomputable def toSupp : AddMonoidAlgebra K Pm →ₐ[K] supportedSubalgebra K Pm :=
  (AddMonoidAlgebra.mapDomainAlgHom K K Pm.subtype).codRestrict _ (mapDomain_mem Pm)

private lemma toSupp_bijective : Function.Bijective (toSupp (K := K) Pm) := by
  classical
  constructor
  · intro x y h
    exact AddMonoidAlgebra.mapDomain_injective Pm.subtype_injective (congrArg Subtype.val h)
  · intro y
    have hy : (y : AddMonoidAlgebra K M) ∈ AddMonoidAlgebra.supported K K (Pm : Set M) := y.2
    rw [AddMonoidAlgebra.mem_supported] at hy
    refine ⟨AddMonoidAlgebra.comapDomain Pm.subtype Pm.subtype_injective
      (y : AddMonoidAlgebra K M), ?_⟩
    apply Subtype.ext
    show AddMonoidAlgebra.mapDomain Pm.subtype _ = _
    exact AddMonoidAlgebra.mapDomain_comapDomain (by
      intro m hm
      exact ⟨⟨m, hy hm⟩, rfl⟩) Pm.subtype_injective

private lemma toSupp_single (m : Pm) :
    ((toSupp Pm (AddMonoidAlgebra.single m (1 : K)) : supportedSubalgebra K Pm) :
      AddMonoidAlgebra K M) = AddMonoidAlgebra.single (m : M) 1 := by
  show AddMonoidAlgebra.mapDomain _ _ = _
  exact AddMonoidAlgebra.mapDomain_single

private lemma toSupp_zero_single (a : K) :
    toSupp Pm (AddMonoidAlgebra.single 0 a) = algebraMap K (supportedSubalgebra K Pm) a := by
  have : (AddMonoidAlgebra.single (0 : Pm) a : AddMonoidAlgebra K Pm) =
      algebraMap K (AddMonoidAlgebra K Pm) a := by
    rfl
  rw [this, AlgHom.commutes]

variable {T : Type*} [CommRing T]

/-- The ring homomorphism on `K[Pm]` determined by `χ^m ↦ r(χ^m) * c(m)`. -/
private noncomputable def twistAux (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) : AddMonoidAlgebra K Pm →+* T :=
  letI : Algebra K T := (r.comp (algebraMap K _)).toAlgebra
  (AddMonoidAlgebra.lift K T Pm
    ((r.toMonoidHom.comp ((toSupp Pm).toMonoidHom.comp (AddMonoidAlgebra.of K Pm))) *
      ((Units.coeHom T).comp (c.comp (AddMonoidHom.toMultiplicative Pm.subtype))))).toRingHom

private lemma twistAux_single (r : supportedSubalgebra K Pm →+* T) (c : Multiplicative M →* Tˣ)
    (m : Pm) :
    twistAux Pm r c (AddMonoidAlgebra.single m 1) =
      r (toSupp Pm (AddMonoidAlgebra.single m 1)) * (c (Multiplicative.ofAdd (m : M)) : T) := by
  letI : Algebra K T := (r.comp (algebraMap K _)).toAlgebra
  unfold twistAux
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The twist of a ring homomorphism `r : K[P] → T` by a character `c : M → T^×`:
`χ^m ↦ r(χ^m) c(m)`, and `r` on the scalars. -/
private noncomputable def twist (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) : supportedSubalgebra K Pm →+* T :=
  (twistAux Pm r c).comp
    (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm.toRingEquiv.toRingHom

private lemma twist_toSupp_single (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) (m : Pm) :
    twist Pm r c (toSupp Pm (AddMonoidAlgebra.single m 1)) =
      r (toSupp Pm (AddMonoidAlgebra.single m 1)) * (c (Multiplicative.ofAdd (m : M)) : T) := by
  have : (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm
      (toSupp Pm (AddMonoidAlgebra.single m (1 : K))) = AddMonoidAlgebra.single m (1 : K) :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  simp only [twist, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, this]
  exact twistAux_single Pm r c m

private lemma twist_algebraMap (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) (a : K) :
    twist Pm r c (algebraMap K _ a) = r (algebraMap K _ a) := by
  letI : Algebra K T := (r.comp (algebraMap K _)).toAlgebra
  have : (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm
      (algebraMap K (supportedSubalgebra K Pm) a) = algebraMap K _ a := AlgEquiv.commutes _ a
  simp only [twist, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, this]
  unfold twistAux
  exact (AlgHom.commutes _ a)

private lemma ringHom_ext_supp (f g : supportedSubalgebra K Pm →+* T)
    (h0 : ∀ a : K, f (algebraMap K _ a) = g (algebraMap K _ a))
    (h1 : ∀ m : Pm, f (toSupp Pm (AddMonoidAlgebra.single m 1)) =
      g (toSupp Pm (AddMonoidAlgebra.single m 1))) : f = g := by
  have hs : Function.Surjective (toSupp (K := K) Pm).toRingHom := (toSupp_bijective Pm).2
  refine (RingHom.cancel_right hs).1 ?_
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun m => ?_)
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [toSupp_zero_single]
    exact h0 a
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact h1 m

private lemma twist_twist_inv (r : supportedSubalgebra K Pm →+* T) (c : Multiplicative M →* Tˣ) :
    twist Pm (twist Pm r c) c⁻¹ = r := by
  refine ringHom_ext_supp Pm _ _ (fun a => ?_) (fun m => ?_)
  · rw [twist_algebraMap, twist_algebraMap]
  · rw [twist_toSupp_single, twist_toSupp_single]
    simp [mul_assoc]

private lemma twist_comp {T' : Type*} [CommRing T'] (h : T →+* T')
    (r : supportedSubalgebra K Pm →+* T) (c : Multiplicative M →* Tˣ) :
    h.comp (twist Pm r c) = twist Pm (h.comp r) ((Units.map (h : T →* T')).comp c) := by
  refine ringHom_ext_supp Pm _ _ (fun a => ?_) (fun m => ?_)
  · simp [twist_algebraMap]
  · simp [twist_toSupp_single]

private lemma twist_toSupp_single' (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) (m : M) (hm : m ∈ Pm) :
    twist Pm r c ⟨AddMonoidAlgebra.single m (1 : K), by
      show _ ∈ AddMonoidAlgebra.supported K K (Pm : Set M)
      rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩ =
      r ⟨AddMonoidAlgebra.single m (1 : K), by
      show _ ∈ AddMonoidAlgebra.supported K K (Pm : Set M)
      rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩ *
        (c (Multiplicative.ofAdd m) : T) := by
  have h := twist_toSupp_single Pm r c ⟨m, hm⟩
  have e : toSupp Pm (AddMonoidAlgebra.single (⟨m, hm⟩ : Pm) (1 : K)) =
      ⟨AddMonoidAlgebra.single m (1 : K), by
      show _ ∈ AddMonoidAlgebra.supported K K (Pm : Set M)
      rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩ :=
    Subtype.ext (toSupp_single Pm ⟨m, hm⟩)
  rw [e] at h
  exact h

end Twist

/-! ### Morphisms into an affine scheme -/

section Spec

/-- The morphism `P ⟶ Spec R` attached to a ring homomorphism `R → Γ(P, ⊤)`. -/
private noncomputable def mkHom {P : Scheme.{u}} {R : Type u} [CommRing R]
    (r : R →+* Γ(P, ⊤)) : P ⟶ Spec (.of R) :=
  P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom r)

/-- The ring homomorphism `R → Γ(P, ⊤)` attached to a morphism `P ⟶ Spec R`. -/
private noncomputable def ringOf {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f : P ⟶ Spec (.of R)) : R →+* Γ(P, ⊤) :=
  (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop))

private lemma ringOf_apply {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f : P ⟶ Spec (.of R)) (x : R) :
    ringOf f x = f.appTop ((Scheme.ΓSpecIso (.of R)).inv x) := rfl

private lemma ringOf_mkHom {P : Scheme.{u}} {R : Type u} [CommRing R]
    (r : R →+* Γ(P, ⊤)) : ringOf (mkHom r) = r := by
  ext x
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)
  simp only [ringOf_apply, mkHom, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  have h2 := congrArg (fun f => f ((Scheme.ΓSpecIso (.of R)).inv x))
    (congrArg CommRingCat.Hom.hom this)
  simpa using h2

private lemma hom_ext_spec {P : Scheme.{u}} {R : Type u} [CommRing R] {f g : P ⟶ Spec (.of R)}
    (h : ringOf f = ringOf g) : f = g := by
  apply ext_to_Spec
  ext x
  exact RingHom.congr_fun h x

private lemma ringOf_comp {P Q : Scheme.{u}} {R : Type u} [CommRing R] (h : P ⟶ Q)
    (f : Q ⟶ Spec (.of R)) :
    ringOf (h ≫ f) = (CommRingCat.Hom.hom h.appTop).comp (ringOf f) := by
  refine RingHom.ext fun x => ?_
  rfl

private lemma ringOf_comp_specMap {P : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R']
    (h : P ⟶ Spec (.of R')) (f : R →+* R') :
    ringOf (h ≫ Spec.map (CommRingCat.ofHom f)) = (ringOf h).comp f := by
  refine RingHom.ext fun x => ?_
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  have h2 : (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of R')).inv (f x) :=
    (congrArg (fun g => g x) (congrArg CommRingCat.Hom.hom this)).symm
  show h.appTop ((Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv x)) = _
  rw [h2]
  rfl

end Spec

/-! ### The twisting isomorphism of fibre products -/

section Pullback

variable {K : Type u} [CommRing K] {M : Type u} [AddCommMonoid M] (Pm : AddSubmonoid M)
  {ι : Type u} (μ : ι → M) (hμ : ∀ j, μ j ∈ Pm)

/-- The character `χ^m` as an element of `K[P]`. -/
private noncomputable def chi (m : M) (hm : m ∈ Pm) : supportedSubalgebra K Pm :=
  ⟨AddMonoidAlgebra.of' K M m, by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩

private lemma twist_chi {T : Type*} [CommRing T] (r : supportedSubalgebra K Pm →+* T)
    (c : Multiplicative M →* Tˣ) (m : M) (hm : m ∈ Pm) :
    twist Pm r c (chi Pm m hm) = r (chi Pm m hm) * (c (Multiplicative.ofAdd m) : T) :=
  twist_toSupp_single' Pm r c m hm

/-- The morphism `X_φ : X_σ → 𝔸^ι` with coordinates `χ^{μ j}`. -/
private noncomputable def xPhi :
    Spec (.of (supportedSubalgebra K Pm)) ⟶ 𝔸(ι; Spec (.of K)) :=
  AffineSpace.homOfVector
    (Spec.map (CommRingCat.ofHom (algebraMap K (supportedSubalgebra K Pm))))
    (fun j => (Scheme.ΓSpecIso (.of (supportedSubalgebra K Pm))).inv (chi Pm (μ j) (hμ j)))

private lemma xPhi_over :
    xPhi Pm μ hμ ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (supportedSubalgebra K Pm))) :=
  AffineSpace.homOfVector_over _ _

private lemma xPhi_coord (j : ι) :
    (xPhi Pm μ hμ).appTop (AffineSpace.coord (Spec (.of K)) j) =
      (Scheme.ΓSpecIso (.of (supportedSubalgebra K Pm))).inv (chi Pm (μ j) (hμ j)) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- The character `λ` pulled back along `b : P ⟶ S`. -/
private noncomputable def charPull {S P : Scheme.{u}} (b : P ⟶ S)
    (lam : Multiplicative M →* Γ(S, ⊤)ˣ) : Multiplicative M →* Γ(P, ⊤)ˣ :=
  (Units.map (CommRingCat.Hom.hom b.appTop : Γ(S, ⊤) →+* Γ(P, ⊤))).comp lam

private lemma charPull_comp {S P Q : Scheme.{u}} (h : Q ⟶ P) (b : P ⟶ S)
    (lam : Multiplicative M →* Γ(S, ⊤)ˣ) :
    (Units.map (CommRingCat.Hom.hom h.appTop : Γ(P, ⊤) →+* Γ(Q, ⊤))).comp
      (charPull b lam) = charPull (h ≫ b) lam := by
  ext m
  rfl

private lemma charPull_inv {S P : Scheme.{u}} (b : P ⟶ S)
    (lam : Multiplicative M →* Γ(S, ⊤)ˣ) : charPull b lam⁻¹ = (charPull b lam)⁻¹ := by
  ext m
  simp [charPull]

variable {S : Scheme.{u}} (g g' : S ⟶ 𝔸(ι; Spec (.of K)))
  (lam : Multiplicative M →* Γ(S, ⊤)ˣ)

/-- The twisted first projection `P ⟶ X_σ`. -/
private noncomputable def twistFst :
    pullback (xPhi Pm μ hμ) g ⟶ Spec (.of (supportedSubalgebra K Pm)) :=
  mkHom (twist Pm (ringOf (pullback.fst (xPhi Pm μ hμ) g)) (charPull (pullback.snd _ _) lam))

private lemma ringOf_twistFst :
    ringOf (twistFst Pm μ hμ g lam) =
      twist Pm (ringOf (pullback.fst (xPhi Pm μ hμ) g)) (charPull (pullback.snd _ _) lam) :=
  ringOf_mkHom _

private lemma twistFst_cond (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
      g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    twistFst Pm μ hμ g lam ≫ xPhi Pm μ hμ = pullback.snd (xPhi Pm μ hμ) g ≫ g' := by
  apply AffineSpace.hom_ext
  · have h1 : pullback.fst (xPhi Pm μ hμ) g ≫ xPhi Pm μ hμ ≫
        𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
        pullback.snd (xPhi Pm μ hμ) g ≫ g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [Category.assoc, Category.assoc, xPhi_over, ← hg, ← h1, xPhi_over]
    apply hom_ext_spec
    rw [ringOf_comp_specMap, ringOf_comp_specMap, ringOf_twistFst]
    exact RingHom.ext fun a => twist_algebraMap Pm _ _ a
  · intro j
    have e1 : (twistFst Pm μ hμ g lam ≫ xPhi Pm μ hμ).appTop
        (AffineSpace.coord (Spec (.of K)) j) =
        ringOf (twistFst Pm μ hμ g lam) (chi Pm (μ j) (hμ j)) := by
      rw [Scheme.Hom.comp_appTop, ringOf_apply]
      show (twistFst Pm μ hμ g lam).appTop ((xPhi Pm μ hμ).appTop _) = _
      rw [xPhi_coord]
    have e2 : (pullback.fst (xPhi Pm μ hμ) g ≫ xPhi Pm μ hμ).appTop
        (AffineSpace.coord (Spec (.of K)) j) =
        ringOf (pullback.fst (xPhi Pm μ hμ) g) (chi Pm (μ j) (hμ j)) := by
      rw [Scheme.Hom.comp_appTop, ringOf_apply]
      show (pullback.fst (xPhi Pm μ hμ) g).appTop ((xPhi Pm μ hμ).appTop _) = _
      rw [xPhi_coord]
    rw [e1, ringOf_twistFst, twist_chi, ← e2, pullback.condition, Scheme.Hom.comp_appTop,
      Scheme.Hom.comp_appTop]
    show _ * _ = (pullback.snd (xPhi Pm μ hμ) g).appTop (g'.appTop _)
    rw [hc j, map_mul, mul_comm]
    rfl

/-- The twisting morphism `X_σ ×_{g} S ⟶ X_σ ×_{g'} S`. -/
private noncomputable def twistMor
    (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    pullback (xPhi Pm μ hμ) g ⟶ pullback (xPhi Pm μ hμ) g' :=
  pullback.lift (twistFst Pm μ hμ g lam) (pullback.snd _ _)
    (twistFst_cond Pm μ hμ g g' lam hg hc)

private lemma twistMor_fst (hg) (hc) :
    twistMor Pm μ hμ g g' lam hg hc ≫ pullback.fst _ _ = twistFst Pm μ hμ g lam :=
  pullback.lift_fst _ _ _

private lemma twistMor_snd (hg) (hc) :
    twistMor Pm μ hμ g g' lam hg hc ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

private lemma twistMor_comp (lam' : Multiplicative M →* Γ(S, ⊤)ˣ) (hlam : lam' = lam⁻¹)
    (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hg' : g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j))
    (hc' : ∀ j, g.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam' (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g'.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    twistMor Pm μ hμ g g' lam hg hc ≫ twistMor Pm μ hμ g' g lam' hg' hc' = 𝟙 _ := by
  subst hlam
  apply pullback.hom_ext
  · rw [Category.assoc, twistMor_fst, Category.id_comp]
    apply hom_ext_spec
    rw [twistFst, ringOf_comp, ringOf_mkHom, twist_comp, ← ringOf_comp, twistMor_fst,
      ringOf_twistFst, charPull_comp, twistMor_snd, charPull_inv, twist_twist_inv]
  · rw [Category.assoc, twistMor_snd, twistMor_snd, Category.id_comp]

end Pullback

/-! ### Preimages of the zero locus of a function -/

section Boundary

private lemma preimage_zeroLocus {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f : P ⟶ Spec (.of R)) (r : R) :
    f.base ⁻¹' (PrimeSpectrum.zeroLocus {r} : Set (PrimeSpectrum R)) =
      ((P.basicOpen (ringOf f r) : Set P))ᶜ := by
  have h1 := Scheme.preimage_basicOpen f ((Scheme.ΓSpecIso (.of R)).inv r)
  rw [basicOpen_eq_of_affine] at h1
  ext x
  have hx := SetLike.ext_iff.1 h1 x
  have hx' : x ∈ f ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔
      r ∉ (show PrimeSpectrum R from f.base x).asIdeal :=
    PrimeSpectrum.mem_basicOpen r (show PrimeSpectrum R from f.base x)
  have hz : x ∈ f.base ⁻¹' (PrimeSpectrum.zeroLocus {r} : Set (PrimeSpectrum R)) ↔
      r ∈ (show PrimeSpectrum R from f.base x).asIdeal :=
    (PrimeSpectrum.mem_zeroLocus (show PrimeSpectrum R from f.base x) {r}).trans
      Set.singleton_subset_iff
  exact hz.trans (not_not.symm.trans (not_congr (hx'.symm.trans hx)))

private lemma preimage_zeroLocus_eq_of_mul_unit {P : Scheme.{u}} {R : Type u} [CommRing R]
    (f f' : P ⟶ Spec (.of R)) (r : R) (v : Γ(P, ⊤)ˣ) (h : ringOf f' r = ringOf f r * v) :
    f'.base ⁻¹' (PrimeSpectrum.zeroLocus {r} : Set (PrimeSpectrum R)) =
      f.base ⁻¹' (PrimeSpectrum.zeroLocus {r} : Set (PrimeSpectrum R)) := by
  rw [preimage_zeroLocus, preimage_zeroLocus, h, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ v.isUnit, inf_top_eq]

end Boundary

section Main

variable {K : Type u} [CommRing K] {M : Type u} [AddCommMonoid M] (Pm : AddSubmonoid M)
  {ι : Type u} (μ : ι → M) (hμ : ∀ j, μ j ∈ Pm)
  {S : Scheme.{u}} (g g' : S ⟶ 𝔸(ι; Spec (.of K)))
  (lam : Multiplicative M →* Γ(S, ⊤)ˣ)

/-- **Twisting the fibre product by a character.** -/
private theorem exists_iso_pullback_twist
    (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    ∃ α : pullback (xPhi Pm μ hμ) g ≅ pullback (xPhi Pm μ hμ) g',
      α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ (m : M) (hm : m ∈ Pm),
        α.hom.base ⁻¹' ((pullback.fst (xPhi Pm μ hμ) g').base ⁻¹'
          (PrimeSpectrum.zeroLocus {chi Pm m hm} : Set (PrimeSpectrum (supportedSubalgebra K Pm)))) =
        (pullback.fst (xPhi Pm μ hμ) g).base ⁻¹'
          (PrimeSpectrum.zeroLocus {chi Pm m hm} :
            Set (PrimeSpectrum (supportedSubalgebra K Pm))) := by
  have hc' : ∀ j, g.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam⁻¹ (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g'.appTop (AffineSpace.coord (Spec (.of K)) j) := by
    intro j
    rw [hc j, ← mul_assoc]
    simp
  refine ⟨⟨twistMor Pm μ hμ g g' lam hg hc, twistMor Pm μ hμ g' g lam⁻¹ hg.symm hc',
    twistMor_comp Pm μ hμ g g' lam lam⁻¹ rfl hg hg.symm hc hc',
    twistMor_comp Pm μ hμ g' g lam⁻¹ lam (inv_inv lam).symm hg.symm hg hc' hc⟩,
    twistMor_snd Pm μ hμ g g' lam hg hc, fun m hm => ?_⟩
  show (twistMor Pm μ hμ g g' lam hg hc ≫ pullback.fst _ _).base ⁻¹' _ = _
  rw [twistMor_fst]
  refine preimage_zeroLocus_eq_of_mul_unit (pullback.fst (xPhi Pm μ hμ) g) _ _
    (charPull (pullback.snd _ _) lam (Multiplicative.ofAdd m)) ?_
  rw [twistFst, ringOf_mkHom, twist_chi]

end Main

/-! ### Adjoining roots of units -/

section Roots

private theorem exists_root_step (K : Type u) [Field K] [CharZero K] (A : Type u) [CommRing A]
    [Nontrivial A] [Algebra K A] (d : ℕ) (hd : 0 < d) (ν : Aˣ) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra K B),
      IsScalarTower K A B ∧ Algebra.Etale A B ∧ Module.Finite A B ∧
      Function.Injective (algebraMap A B) ∧
      ∃ y : Bˣ, y ^ d = Units.map (algebraMap A B : A →* B) ν := by
  set g : Polynomial A := Polynomial.X ^ d - Polynomial.C (ν : A) with hgdef
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ hd.ne'
  have hnat : g.natDegree = d := Polynomial.natDegree_X_pow_sub_C
  obtain ⟨⟨b, hb⟩, hetale⟩ := AdjoinRoot.exists_basis_pow_root_and_etale_of_isUnit_derivative hg
  have hroot : AdjoinRoot.root g ^ d = algebraMap A (AdjoinRoot g) (ν : A) := by
    have h0 : AdjoinRoot.mk g (Polynomial.X ^ d - Polynomial.C (ν : A)) = 0 := by
      rw [← hgdef]; exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    exact h0
  have hrootu : IsUnit (AdjoinRoot.root g) := by
    have : IsUnit (AdjoinRoot.root g ^ d) := by
      rw [hroot]; exact (ν.isUnit.map _)
    exact (isUnit_pow_iff hd.ne').1 this
  have hdu : IsUnit ((d : ℕ) : A) := by
    have : IsUnit ((d : ℕ) : K) := by
      rw [isUnit_iff_ne_zero]; exact_mod_cast hd.ne'
    simpa using this.map (algebraMap K A)
  have hder : IsUnit (AdjoinRoot.mk g (Polynomial.derivative g)) := by
    have : Polynomial.derivative g =
        Polynomial.C ((d : ℕ) : A) * Polynomial.X ^ (d - 1) := by
      rw [hgdef, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero]
    rw [this, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    exact (hdu.map _).mul (hrootu.pow _)
  obtain ⟨het, hfin⟩ := hetale hder
  have hlt : 0 < g.natDegree := by rw [hnat]; exact hd
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, inferInstance, inferInstance, het, hfin, ?_,
    hrootu.unit, ?_⟩
  · intro a a' h
    have hb0 : b ⟨0, hlt⟩ = 1 := by rw [hb]; simp
    have h1 : ∀ x : A, b.repr (algebraMap A (AdjoinRoot g) x) ⟨0, hlt⟩ = x := by
      intro x
      have : algebraMap A (AdjoinRoot g) x = x • b ⟨0, hlt⟩ := by
        rw [hb0, Algebra.algebraMap_eq_smul_one]
      rw [this, map_smul, Module.Basis.repr_self]
      simp
    rw [← h1 a, ← h1 a', h]
  · apply Units.ext
    simp [hroot]

/-- Adjoining finitely many roots `y_i ^ d_i = ν_i` of units is finite étale and injective. -/
private theorem exists_roots (K : Type u) [Field K] [CharZero K] :
    ∀ (n : ℕ) (A : Type u) [CommRing A] [Nontrivial A] [Algebra K A] (d : Fin n → ℕ)
      (_ : ∀ i, 0 < d i) (ν : Fin n → Aˣ),
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra K B),
      IsScalarTower K A B ∧ Algebra.Etale A B ∧ Module.Finite A B ∧
      Function.Injective (algebraMap A B) ∧
      ∃ y : Fin n → Bˣ, ∀ i, y i ^ d i = Units.map (algebraMap A B : A →* B) (ν i) := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ d hd ν
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Function.injective_id, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A _ _ _ d hd ν
    obtain ⟨A₁, _, _, _, hT1, het1, hfin1, hinj1, y₀, hy₀⟩ :=
      exists_root_step K A (d 0) (hd 0) (ν 0)
    haveI : Nontrivial A₁ := hinj1.nontrivial
    obtain ⟨B, _, _, _, hT2, het2, hfin2, hinj2, y', hy'⟩ :=
      ih A₁ (fun i => d i.succ) (fun i => hd i.succ)
        (fun i => Units.map (algebraMap A A₁ : A →* A₁) (ν i.succ))
    letI : Algebra A B := ((algebraMap A₁ B).comp (algebraMap A A₁)).toAlgebra
    haveI : IsScalarTower A A₁ B := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun x => by
      show algebraMap K B x = algebraMap A₁ B (algebraMap A A₁ (algebraMap K A x))
      rw [← IsScalarTower.algebraMap_apply K A A₁ x, ← IsScalarTower.algebraMap_apply K A₁ B x])
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
      Algebra.Etale.comp A A₁ B, Module.Finite.trans A₁ B, ?_,
      Fin.cons (Units.map (algebraMap A₁ B : A₁ →* B) y₀) y', ?_⟩
    · exact hinj2.comp hinj1
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        rw [← map_pow, hy₀]
        rfl
      · simp only [Fin.cons_succ]
        rw [hy' i]
        rfl

end Roots

/-! ### Characters from a Smith normal form -/

section Characters

universe v w

/-- Characters extending prescribed values on an independent family, after taking roots. -/
private theorem exists_character_data {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {k : ℕ} (μ : Fin k → M) (hμ : LinearIndependent ℤ μ)
    {G : Type v} [CommGroup G] (u : Fin k → G) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (_ : ∀ i, 0 < d i) (ν : Fin n → G),
      ∀ {H : Type w} [CommGroup H] (ρ : G →* H) (y : Fin n → H),
        (∀ i, y i ^ d i = ρ (ν i)) →
        ∃ lam : Multiplicative M →* H, ∀ j, lam (Multiplicative.ofAdd (μ j)) = ρ (u j) := by
  classical
  let b0 := Module.Free.chooseBasis ℤ M
  let L : Submodule ℤ M := Submodule.span ℤ (Set.range μ)
  obtain ⟨n, S⟩ := Submodule.smithNormalForm b0 L
  let bL : Module.Basis (Fin k) ℤ L := Module.Basis.span hμ
  let ε : L →ₗ[ℤ] Additive G := bL.constr ℤ (fun j => Additive.ofMul (u j))
  have hε : ∀ j, ε (bL j) = Additive.ofMul (u j) := fun j => by
    simp [ε]
  have hbL : ∀ j, (bL j : M) = μ j := fun j => congrArg Subtype.val (Module.Basis.span_apply hμ j)
  have ha : ∀ i, S.a i ≠ 0 := by
    intro i h0
    have h1 : ((S.bN i : L) : M) = 0 := by rw [S.snf i, h0, zero_smul]
    exact S.bN.ne_zero i (Subtype.ext h1)
  refine ⟨n, fun i => (S.a i).natAbs, fun i => Int.natAbs_pos.2 (ha i),
    fun i => (Additive.toMul (ε (S.bN i))) ^ (S.a i).sign, ?_⟩
  intro H _ ρ y hy
  let ρ' : Additive G →ₗ[ℤ] Additive H := (MonoidHom.toAdditive ρ).toIntLinearMap
  let lamTilde : M →ₗ[ℤ] Additive H :=
    S.bM.constr ℤ (Function.extend S.f (fun i => Additive.ofMul (y i)) 0)
  have hlam : ∀ i, lamTilde (S.bM (S.f i)) = Additive.ofMul (y i) := by
    intro i
    simp only [lamTilde, Module.Basis.constr_basis]
    exact S.f.injective.extend_apply _ _ _
  have hcomp : lamTilde ∘ₗ L.subtype = ρ' ∘ₗ ε := by
    refine S.bN.ext (fun i => ?_)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [S.snf i, map_smul, hlam]
    have hs : (S.a i).sign * (S.a i).sign = 1 := by
      rcases lt_trichotomy (S.a i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
      · exact absurd h (ha i)
      · rw [Int.sign_eq_one_of_pos h]; norm_num
    have h1 : y i ^ S.a i = ρ (Additive.toMul (ε (S.bN i))) := by
      have e : S.a i = ((S.a i).natAbs : ℤ) * (S.a i).sign := by
        rw [mul_comm]; exact (Int.sign_mul_natAbs _).symm
      have hy' : y i ^ (S.a i).natAbs = ρ (Additive.toMul (ε (S.bN i)) ^ (S.a i).sign) := hy i
      rw [e, zpow_mul, zpow_natCast, hy', ← map_zpow, ← zpow_mul, hs, zpow_one]
    show (S.a i) • Additive.ofMul (y i) = Additive.ofMul (ρ (Additive.toMul (ε (S.bN i))))
    rw [← ofMul_zpow, h1]
  refine ⟨{ toFun := fun x => Additive.toMul (lamTilde (Multiplicative.toAdd x))
            map_one' := by simp
            map_mul' := by intro a b; simp }, fun j => ?_⟩
  show Additive.toMul (lamTilde (μ j)) = ρ (u j)
  have := LinearMap.congr_fun hcomp (bL j)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, hbL, hε] at this
  rw [this]
  rfl

/-- The dual vectors `φ^* e_j^*` are linearly independent when `φ ⊗ ℚ` is surjective. -/
private theorem linearIndependent_of_surjective_baseChange {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] {k : ℕ} (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (Fin k → ℤ))
    (hφ : Function.Surjective (φ.baseChange ℚ)) (μ : Fin k → M)
    (hμ : ∀ j n, p (μ j) n = φ n j) : LinearIndependent ℤ μ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let ψ : (Fin k → ℤ) →ₗ[ℤ] ℤ := ∑ j, c j • LinearMap.proj j
  have h0 : ψ ∘ₗ φ = 0 := by
    refine LinearMap.ext fun n => ?_
    have h1 := congrArg (fun m => p m n) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hμ,
      LinearMap.zero_apply, smul_eq_mul] at h1
    simpa [ψ] using h1
  have h2 : LinearMap.baseChange ℚ ψ = 0 := by
    have : LinearMap.baseChange ℚ ψ ∘ₗ φ.baseChange ℚ = 0 := by
      rw [← LinearMap.baseChange_comp, h0, LinearMap.baseChange_zero]
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := hφ x
    exact LinearMap.congr_fun this z
  have h3 := LinearMap.congr_fun h2 ((1 : ℚ) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ)))
  rw [LinearMap.baseChange_tmul, LinearMap.zero_apply] at h3
  have h4 := congrArg (TensorProduct.rid ℤ ℚ) h3
  have hψ : ψ (Pi.single j (1 : ℤ)) = c j := by
    simp [ψ, Pi.single_apply]
  rw [hψ, TensorProduct.rid_tmul] at h4
  simp only [map_zero] at h4
  have : ((c j : ℤ) : ℚ) = 0 := by simpa using h4
  exact_mod_cast this

end Characters

/-! ### The étale cover -/

section Cover

/-- The étale cover of an affine normal variety by a finite étale algebra, cut down to an affine
integral neighbourhood of a closed point over `v`. -/
private theorem exists_etale_cover {K : Type u} [Field K] {V : Scheme.{u}}
    {sV : V ⟶ Spec (.of K)} (hV : Mori.IsNormalVariety K sV) [IsAffine V] (v : V)
    (hv : IsClosed ({v} : Set V))
    {B : Type u} [CommRing B] [Algebra Γ(V, ⊤) B] (het : Algebra.Etale Γ(V, ⊤) B)
    (hfin : Module.Finite Γ(V, ⊤) B) (hinj : Function.Injective (algebraMap Γ(V, ⊤) B)) :
    ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V) (v₁ : V₁) (ρ : B →+* Γ(V₁, ⊤)),
      Mori.IsNormalVariety K (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
      e.base v₁ = v ∧ ∀ a : Γ(V, ⊤), e.appTop a = ρ (algebraMap Γ(V, ⊤) B a) := by
  classical
  haveI : IsNormal V := hV.2
  have hvar : IsVariety K sV := hV.1
  haveI : LocallyOfFiniteType sV := hvar.toLocallyOfFiniteType
  let f : Spec (.of B) ⟶ Spec (.of Γ(V, ⊤)) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) B))
  haveI hf : Etale f := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 het
  let e₀ : Spec (.of B) ⟶ V := f ≫ inv V.toSpecΓ
  haveI : Etale e₀ := inferInstance
  haveI : IsNormal (Spec (.of B)) := isNormal_of_etale e₀
  haveI : LocallyOfFiniteType (e₀ ≫ sV) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of B)) :=
    LocallyOfFiniteType.isLocallyNoetherian (e₀ ≫ sV)
  haveI : Surjective f := by
    refine ⟨?_⟩
    intro p
    have : Algebra.IsIntegral Γ(V, ⊤) B := Algebra.IsIntegral.of_finite Γ(V, ⊤) B
    haveI : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal B) (by
      intro x hx
      have : algebraMap Γ(V, ⊤) B x = 0 := Ideal.mem_bot.1 hx
      have hx0 : x = 0 := hinj (this.trans (map_zero _).symm)
      rw [hx0]; exact zero_mem _)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQp⟩
  haveI : Surjective e₀ := inferInstance
  have hZc : IsClosed (e₀.base ⁻¹' {v}) := hv.preimage e₀.base.hom.continuous
  have hZne : (e₀.base ⁻¹' {v}).Nonempty := by
    obtain ⟨w, hw⟩ := Surjective.surj (f := e₀) v
    exact ⟨w, hw⟩
  obtain ⟨w, hwZ, hwc⟩ := (closedPoints_of_locallyOfFiniteType_field K).2.1 (e₀ ≫ sV) _ hZc hZne
  obtain ⟨⟨U, hU, hUint, -⟩, -⟩ :=
    exists_opens_connectedComponents_isIntegral_of_isNormal (X := Spec (.of B))
  have hwU : w ∈ U (ConnectedComponents.mk w) := by
    rw [← SetLike.mem_coe, hU]; rfl
  obtain ⟨O, hOaff, hwO, hOU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Scheme.isBasis_affineOpens (Spec (.of B))) hwU
  have hOaff' : IsAffineOpen O := hOaff
  haveI : IsAffine (Scheme.Opens.toScheme O) := hOaff'
  haveI : IsIntegral (U (ConnectedComponents.mk w)) := (hUint _).1
  haveI : Nonempty (Scheme.Opens.toScheme O) := ⟨⟨w, hwO⟩⟩
  haveI : IsIntegral (Scheme.Opens.toScheme O) :=
    isIntegral_of_isOpenImmersion ((Spec (.of B)).homOfLE hOU)
  haveI : IsNormal (Scheme.Opens.toScheme O) := isNormal_open O
  haveI : Etale (Scheme.Opens.ι O ≫ e₀) := inferInstance
  have hsep : IsSeparated ((Scheme.Opens.ι O ≫ e₀) ≫ sV) := inferInstance
  have hlft : LocallyOfFiniteType ((Scheme.Opens.ι O ≫ e₀) ≫ sV) := inferInstance
  have hqc : QuasiCompact ((Scheme.Opens.ι O ≫ e₀) ≫ sV) := inferInstance
  refine ⟨Scheme.Opens.toScheme O, Scheme.Opens.ι O ≫ e₀, ⟨w, hwO⟩,
    ((Scheme.Opens.ι O).appTop.hom).comp (Scheme.ΓSpecIso (.of B)).inv.hom, ?_,
    inferInstance, inferInstance, ?_, hwZ, ?_⟩
  · exact ⟨(Mori.isVariety_iff K _).2 ⟨inferInstance, hsep, hlft, hqc⟩, inferInstance⟩
  · have h := hwc.preimage (Scheme.Opens.ι O).base.hom.continuous
    convert h using 1
    ext x
    exact ⟨fun hx => by
        have hx' := Set.mem_singleton_iff.1 hx
        rw [hx']; rfl,
      fun hx => Set.mem_singleton_iff.2 (Subtype.ext hx)⟩
  · intro a
    have h1 : (inv V.toSpecΓ).appTop a = (Scheme.ΓSpecIso Γ(V, ⊤)).inv a := by
      have h := Scheme.Hom.comp_appTop (inv V.toSpecΓ) V.toSpecΓ
      rw [IsIso.inv_hom_id] at h
      have h2 := congrArg (fun g => g ((Scheme.ΓSpecIso Γ(V, ⊤)).inv a))
        (congrArg CommRingCat.Hom.hom h)
      simp only [Scheme.toSpecΓ_appTop, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at h2
      rw [Iso.inv_hom_id_apply] at h2
      exact h2.symm
    have h3 : f.appTop ((Scheme.ΓSpecIso (.of Γ(V, ⊤))).inv a) =
        (Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(V, ⊤) B a) :=
      (congrArg (fun g => g a) (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Γ(V, ⊤) B))))).symm
    show (Scheme.Opens.ι O).appTop (f.appTop ((inv V.toSpecΓ).appTop a)) = _
    rw [h1]
    exact congrArg (CommRingCat.Hom.hom (Scheme.Opens.ι O).appTop) h3

end Cover

end TorusTwist

/-- **Twisting by a unit.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly convex rational polyhedral cone,
`φ : N → ℤ^k` with `φ ⊗ ℚ` surjective and `φ^* e_j^* = μ j ∈ P_σ`, and `X_φ : X_σ → 𝔸^k` the
morphism with `X_φ^* t_j = χ^{μ j}`. Let `V` be a normal affine variety over `K`, `v ∈ V` a
closed point, and `ζ, ζ'` the coordinates of two morphisms `V → 𝔸^k` with `ζ' j = u j * ζ j` for
units `u j`. Then there are a normal affine variety `V₁`, an étale `e : V₁ → V`, a closed point
`v₁ ↦ v`, and an isomorphism `X_σ ×_{𝔸^k, ζ e} V₁ ≅ X_σ ×_{𝔸^k, ζ' e} V₁` over `V₁` under which
the preimages of the toric boundary `∂X_σ` correspond. -/
@[mmp "lem_tsr_torus_twist"]
public theorem PointedCone.IsRationalPolyhedral.exists_etale_iso_pullback_of_eq_units_mul
    {K : Type u} [Field K] [CharZero K] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {k : ℕ} (φ : N →ₗ[ℤ] (Fin k → ℤ))
    (hφ : Function.Surjective (φ.baseChange ℚ)) (μ : Fin k → M)
    (hμ : ∀ j n, p (μ j) n = φ n j)
    (hμσ : ∀ j, μ j ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (Xφ : affineToricVariety K 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ 𝔸(ULift.{u} (Fin k); Spec (.of K)))
    (hXφ : Xφ = AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom
        (algebraMap K (supportedSubalgebra K (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
      (fun j => (Scheme.ΓSpecIso _).inv
        (⟨AddMonoidAlgebra.of' K M (μ j.down), by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
            (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 (hμσ j.down))⟩ :
          supportedSubalgebra K (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of K)) (hV : Mori.IsNormalVariety K sV) [IsAffine V]
    (v : V) (hv : IsClosed ({v} : Set V)) (ζ ζ' : Fin k → Γ(V, ⊤)) (u : Fin k → Γ(V, ⊤)ˣ)
    (hζ : ∀ j, ζ' j = u j * ζ j) :
    ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V) (v₁ : V₁)
      (α : pullback Xφ (e ≫ AffineSpace.homOfVector sV (fun j => ζ j.down)) ≅
        pullback Xφ (e ≫ AffineSpace.homOfVector sV (fun j => ζ' j.down))),
      Mori.IsNormalVariety K (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
      e.base v₁ = v ∧ α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      α.hom.base ⁻¹'
          ((pullback.fst Xφ (e ≫ AffineSpace.homOfVector sV (fun j => ζ' j.down))).base ⁻¹'
            ((toricBoundary K 𝕜 p σ).support : Set (affineToricVariety K 𝕜 p σ))) =
        (pullback.fst Xφ (e ≫ AffineSpace.homOfVector sV (fun j => ζ j.down))).base ⁻¹'
          ((toricBoundary K 𝕜 p σ).support : Set (affineToricVariety K 𝕜 p σ)) := by
  classical
  have hbij := LinearMap.IsPerfPair.bijective_left p
  let eM : M ≃ₗ[ℤ] Module.Dual ℤ N := LinearEquiv.ofBijective p hbij
  haveI : Module.Free ℤ M := Module.Free.of_equiv eM.symm
  haveI : Module.Finite ℤ M := Module.Finite.equiv eM.symm
  have hli : LinearIndependent ℤ μ :=
    TorusTwist.linearIndependent_of_surjective_baseChange p φ hφ μ hμ
  obtain rfl : Xφ = TorusTwist.xPhi (K := K) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (fun j : ULift.{u} (Fin k) => μ j.down) (fun j => hμσ j.down) := hXφ
  haveI : Nontrivial Γ(V, ⊤) := (V.presheaf.germ ⊤ v trivial).hom.domain_nontrivial
  letI : Algebra K Γ(V, ⊤) := (TorusTwist.ringOf sV).toAlgebra
  obtain ⟨n, d, hd, ν, hD⟩ := TorusTwist.exists_character_data μ hli u
  obtain ⟨B, _, _, _, hT, het, hfin, hinj, y, hy⟩ :=
    TorusTwist.exists_roots K n Γ(V, ⊤) d hd ν
  obtain ⟨V₁, e, v₁, ρ, hnorm, haff, hetale, hcl, hbase, he⟩ :=
    TorusTwist.exists_etale_cover hV v hv het hfin hinj
  let ρ' : Γ(V, ⊤)ˣ →* Γ(V₁, ⊤)ˣ :=
    Units.map (CommRingCat.Hom.hom e.appTop : Γ(V, ⊤) →+* Γ(V₁, ⊤))
  obtain ⟨lam, hlam⟩ := hD ρ' (fun i => Units.map (ρ : B →* Γ(V₁, ⊤)) (y i)) (by
    intro i
    rw [← map_pow, hy i]
    exact Units.ext (he _).symm)
  have hcoord : ∀ (z : ULift.{u} (Fin k) → Γ(V, ⊤)) (j : ULift.{u} (Fin k)),
      (e ≫ AffineSpace.homOfVector sV z).appTop (AffineSpace.coord (Spec (.of K)) j) =
        e.appTop (z j) := by
    intro z j
    rw [Scheme.Hom.comp_appTop]
    show e.appTop ((AffineSpace.homOfVector sV z).appTop _) = _
    rw [AffineSpace.homOfVector_appTop_coord]
  obtain ⟨α, hα1, hα2⟩ := TorusTwist.exists_iso_pullback_twist (K := K)
    (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (fun j : ULift.{u} (Fin k) => μ j.down)
    (fun j => hμσ j.down) (e ≫ AffineSpace.homOfVector sV (fun j => ζ j.down))
    (e ≫ AffineSpace.homOfVector sV (fun j => ζ' j.down)) lam
    (by rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_over])
    (by
      intro j
      rw [hcoord, hcoord]
      show e.appTop (ζ' j.down) = ((lam (Multiplicative.ofAdd (μ j.down)) : Γ(V₁, ⊤)ˣ) :
        Γ(V₁, ⊤)) * e.appTop (ζ j.down)
      rw [hζ, map_mul, hlam]
      rfl)
  obtain ⟨m₀, hm₀, hray⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hb := PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := K) p hσ hσs
    hm₀ (fun ρ' v' hρ _ hhull => hray ρ' hρ v' hhull)
  refine ⟨V₁, e, v₁, α, hnorm, haff, hetale, hcl, hbase, hα1, ?_⟩
  rw [hb]
  exact hα2 m₀ hm₀

end MMP

end
