module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial
public import MMP.RingTheory.Etale.MonicUnitDerivative
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Toric.Normal

/-!
# Re-basing a toroidal chart

Let `(B, D_B)` be an snc pair, `f : X → B` a morphism from a normal variety and `x ∈ X` a closed
point. Given a toroidal chart of `f` with respect to `(D_X, D_B)` at `x`, with snc chart
`(q : V → B, b', z, i)` and cone `(σ, φ : N → ℤ^k)`, and a second snc chart
`(q₁ : V₁ → B, b₁, z₁, i)` of `(B, D_B)` at `f(x)` with the same `k` coordinates and the same
labelling `i`, the toroidal chart can be moved onto the second snc chart: after an étale base
change `e : V₂ → V₁` through a point `b₂ ↦ b₁`, there is a toroidal chart of `f` at `x` with snc
chart `(q₁ ∘ e, b₂, z₁ ∘ e, i)` and the same cone `(σ, φ)`.

The two charts are compared on a common étale neighbourhood `V₃ ⊆ V ×_B V₁`, where the pulled
back coordinates differ by units, `r^* z_j = u_j r₁^* z_{1,j}`; a further étale cover absorbs
these units into an automorphism of the toric model, and the étale neighbourhood `W` of the given
chart is base changed accordingly.

## Main results

* `ToroidalChart.exists_rebase`: a toroidal chart of `f` at `x` can be moved onto any snc chart of
  `(B, D_B)` at `f(x)` with the same coordinates and labelling, after an étale base change.

## Implementation notes

* A toroidal chart is data (`ToroidalChart`), and the identity of its snc chart and cone with
  prescribed ones would be an equation between dependently typed fields. The conclusion therefore
  lists the fields of the new chart directly: its snc chart is `(e ≫ q₁, b₂, z₂, c.i)` with
  `z₂ j = e.appTop (z₁ j)`, its lattice, cone and homomorphism are those of `c`, and the
  existential provides the remaining data `W`, `p`, `w` and the étale morphism to the toric model
  together with the conditions of `ToroidalChart`, in the form of its fields. The chart itself is
  assembled from them by the anonymous constructor of `ToroidalChart`.
* The coordinates `z₁ ∘ e : V₂ → 𝔸^k` are given by the pulled-back functions `e.appTop (z₁ j)`.
* The base field is any field `k` of characteristic zero, in place of `ℂ`; characteristic zero is
  needed for the Kummer covers which absorb the units `u_j`.
* The divisor `D_X` is not assumed to be reduced.
* The lattice of a toroidal chart lies in `Type`, while the schemes lie in `Type u`. The twisting
  of a fibre product `X_σ ×_{𝔸^k} V₃` by a character of the character lattice, which absorbs the
  units `u_j` after an étale cover, is therefore carried out here for a character lattice in
  `Type`. The twist is the isomorphism `χ^m ⊗ 1 ↦ χ^m ⊗ λ(m)` of `K[P_σ] ⊗ 𝒪(V₁)`, built from
  the universal property of the fibre product, and the character `λ` is obtained from a Smith
  normal form of the span of the vectors `φ^* e_j^*` after adjoining roots of the units.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace ChartRebase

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
    have h' := congrArg Subtype.val h
    exact AddMonoidAlgebra.mapDomain_injective Pm.subtype_injective h'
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

private lemma appTop_specMap_inv {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv a) =
      (Scheme.ΓSpecIso (.of S)).inv (f a) :=
  (congrArg (fun g => g a) (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)))).symm

end Spec

/-! ### The twisting isomorphism of fibre products -/

section Pullback

variable {K : Type u} [CommRing K] {M : Type} [AddCommMonoid M] (Pm : AddSubmonoid M)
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
private noncomputable def Xphi :
    Spec (.of (supportedSubalgebra K Pm)) ⟶ 𝔸(ι; Spec (.of K)) :=
  AffineSpace.homOfVector
    (Spec.map (CommRingCat.ofHom (algebraMap K (supportedSubalgebra K Pm))))
    (fun j => (Scheme.ΓSpecIso (.of (supportedSubalgebra K Pm))).inv (chi Pm (μ j) (hμ j)))

private lemma Xphi_over :
    Xphi Pm μ hμ ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (supportedSubalgebra K Pm))) :=
  AffineSpace.homOfVector_over _ _

private lemma Xphi_coord (j : ι) :
    (Xphi Pm μ hμ).appTop (AffineSpace.coord (Spec (.of K)) j) =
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
    pullback (Xphi Pm μ hμ) g ⟶ Spec (.of (supportedSubalgebra K Pm)) :=
  mkHom (twist Pm (ringOf (pullback.fst (Xphi Pm μ hμ) g)) (charPull (pullback.snd _ _) lam))

private lemma ringOf_twistFst :
    ringOf (twistFst Pm μ hμ g lam) =
      twist Pm (ringOf (pullback.fst (Xphi Pm μ hμ) g)) (charPull (pullback.snd _ _) lam) :=
  ringOf_mkHom _

private lemma twistFst_cond (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
      g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    twistFst Pm μ hμ g lam ≫ Xphi Pm μ hμ = pullback.snd (Xphi Pm μ hμ) g ≫ g' := by
  apply AffineSpace.hom_ext
  · have h1 : pullback.fst (Xphi Pm μ hμ) g ≫ Xphi Pm μ hμ ≫
        𝔸(ι; Spec (.of K)) ↘ Spec (.of K) =
        pullback.snd (Xphi Pm μ hμ) g ≫ g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [Category.assoc, Category.assoc, Xphi_over, ← hg, ← h1, Xphi_over]
    apply hom_ext_spec
    rw [ringOf_comp_specMap, ringOf_comp_specMap, ringOf_twistFst]
    exact RingHom.ext fun a => twist_algebraMap Pm _ _ a
  · intro j
    have e1 : (twistFst Pm μ hμ g lam ≫ Xphi Pm μ hμ).appTop
        (AffineSpace.coord (Spec (.of K)) j) =
        ringOf (twistFst Pm μ hμ g lam) (chi Pm (μ j) (hμ j)) := by
      rw [Scheme.Hom.comp_appTop, ringOf_apply]
      show (twistFst Pm μ hμ g lam).appTop ((Xphi Pm μ hμ).appTop _) = _
      rw [Xphi_coord]
    have e2 : (pullback.fst (Xphi Pm μ hμ) g ≫ Xphi Pm μ hμ).appTop
        (AffineSpace.coord (Spec (.of K)) j) =
        ringOf (pullback.fst (Xphi Pm μ hμ) g) (chi Pm (μ j) (hμ j)) := by
      rw [Scheme.Hom.comp_appTop, ringOf_apply]
      show (pullback.fst (Xphi Pm μ hμ) g).appTop ((Xphi Pm μ hμ).appTop _) = _
      rw [Xphi_coord]
    rw [e1, ringOf_twistFst, twist_chi, ← e2, pullback.condition, Scheme.Hom.comp_appTop,
      Scheme.Hom.comp_appTop]
    show _ * _ = (pullback.snd (Xphi Pm μ hμ) g).appTop (g'.appTop _)
    rw [hc j, map_mul, mul_comm]
    rfl

/-- The twisting morphism `X_σ ×_{g} S ⟶ X_σ ×_{g'} S`. -/
private noncomputable def twistMor
    (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    pullback (Xphi Pm μ hμ) g ⟶ pullback (Xphi Pm μ hμ) g' :=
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

variable {K : Type u} [CommRing K] {M : Type} [AddCommMonoid M] (Pm : AddSubmonoid M)
  {ι : Type u} (μ : ι → M) (hμ : ∀ j, μ j ∈ Pm)
  {S : Scheme.{u}} (g g' : S ⟶ 𝔸(ι; Spec (.of K)))
  (lam : Multiplicative M →* Γ(S, ⊤)ˣ)

/-- **Twisting the fibre product by a character.** -/
private theorem exists_iso_pullback_twist
    (hg : g ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K) = g' ≫ 𝔸(ι; Spec (.of K)) ↘ Spec (.of K))
    (hc : ∀ j, g'.appTop (AffineSpace.coord (Spec (.of K)) j) =
      (lam (Multiplicative.ofAdd (μ j)) : Γ(S, ⊤)) *
        g.appTop (AffineSpace.coord (Spec (.of K)) j)) :
    ∃ α : pullback (Xphi Pm μ hμ) g ≅ pullback (Xphi Pm μ hμ) g',
      α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ (m : M) (hm : m ∈ Pm),
        α.hom.base ⁻¹' ((pullback.fst (Xphi Pm μ hμ) g').base ⁻¹'
          (PrimeSpectrum.zeroLocus {chi Pm m hm} : Set (PrimeSpectrum (supportedSubalgebra K Pm)))) =
        (pullback.fst (Xphi Pm μ hμ) g).base ⁻¹'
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
  refine preimage_zeroLocus_eq_of_mul_unit (pullback.fst (Xphi Pm μ hμ) g) _ _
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
  have hvar : AlgebraicGeometry.IsVariety K sV := hV.1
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
  obtain ⟨w, hwZ, hwc⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field K).2.1 (e₀ ≫ sV) _ hZc hZne
  obtain ⟨⟨U, hU, hUint, -⟩, -⟩ :=
    MMP.exists_opens_connectedComponents_isIntegral_of_isNormal (X := Spec (.of B))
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

/-- **Twisting by a unit** (the torus twist, for a character lattice `M` in `Type`). -/
private theorem torusTwist
    {K : Type u} [Field K] [CharZero K] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {k : ℕ} (φ : N →ₗ[ℤ] (Fin k → ℤ))
    (hφ : Function.Surjective (φ.baseChange ℚ)) (μ : Fin k → M)
    (hμ : ∀ j n, p (μ j) n = φ n j)
    (hμσ : ∀ j, μ j ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of K)) (hV : Mori.IsNormalVariety K sV) [IsAffine V]
    (v : V) (hv : IsClosed ({v} : Set V)) (ζ ζ' : Fin k → Γ(V, ⊤)) (u : Fin k → Γ(V, ⊤)ˣ)
    (hζ : ∀ j, ζ' j = u j * ζ j) :
    ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V) (v₁ : V₁)
      (α : pullback (Xphi (K := K) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun j : ULift.{u} (Fin k) => μ j.down) (fun j => hμσ j.down))
          (e ≫ AffineSpace.homOfVector sV (fun j => ζ j.down)) ≅
        pullback (Xphi (K := K) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun j : ULift.{u} (Fin k) => μ j.down) (fun j => hμσ j.down))
          (e ≫ AffineSpace.homOfVector sV (fun j => ζ' j.down))),
      Mori.IsNormalVariety K (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
      e.base v₁ = v ∧ α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      α.hom.base ⁻¹'
          ((pullback.fst (Xphi (K := K) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
              (fun j : ULift.{u} (Fin k) => μ j.down) (fun j => hμσ j.down))
              (e ≫ AffineSpace.homOfVector sV (fun j => ζ' j.down))).base ⁻¹'
            ((toricBoundary K 𝕜 p σ).support : Set (affineToricVariety K 𝕜 p σ))) =
        (pullback.fst (Xphi (K := K) (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
              (fun j : ULift.{u} (Fin k) => μ j.down) (fun j => hμσ j.down))
              (e ≫ AffineSpace.homOfVector sV (fun j => ζ j.down))).base ⁻¹'
          ((toricBoundary K 𝕜 p σ).support : Set (affineToricVariety K 𝕜 p σ)) := by
  classical
  have hbij := LinearMap.IsPerfPair.bijective_left p
  let eM : M ≃ₗ[ℤ] Module.Dual ℤ N := LinearEquiv.ofBijective p hbij
  haveI : Module.Free ℤ M := Module.Free.of_equiv eM.symm
  haveI : Module.Finite ℤ M := Module.Finite.equiv eM.symm
  have hli : LinearIndependent ℤ μ :=
    linearIndependent_of_surjective_baseChange p φ hφ μ hμ
  haveI : Nontrivial Γ(V, ⊤) := (V.presheaf.germ ⊤ v trivial).hom.domain_nontrivial
  letI : Algebra K Γ(V, ⊤) := (ringOf sV).toAlgebra
  obtain ⟨n, d, hd, ν, hD⟩ := exists_character_data μ hli (fun j => u j)
  obtain ⟨B, _, _, _, hT, het, hfin, hinj, y, hy⟩ :=
    exists_roots K n Γ(V, ⊤) d hd ν
  obtain ⟨V₁, e, v₁, ρ, hnorm, haff, hetale, hcl, hbase, he⟩ :=
    exists_etale_cover hV v hv het hfin hinj
  let ρ' : Γ(V, ⊤)ˣ →* Γ(V₁, ⊤)ˣ :=
    Units.map (CommRingCat.Hom.hom e.appTop : Γ(V, ⊤) →+* Γ(V₁, ⊤))
  obtain ⟨lam, hlam⟩ := hD ρ' (fun i => Units.map (ρ : B →* Γ(V₁, ⊤)) (y i)) (by
    intro i
    rw [← map_pow, hy i]
    apply Units.ext
    exact (he _).symm)
  have hcoord : ∀ (z : ULift.{u} (Fin k) → Γ(V, ⊤)) (j : ULift.{u} (Fin k)),
      (e ≫ AffineSpace.homOfVector sV z).appTop (AffineSpace.coord (Spec (.of K)) j) =
        e.appTop (z j) := by
    intro z j
    rw [Scheme.Hom.comp_appTop]
    show e.appTop ((AffineSpace.homOfVector sV z).appTop _) = _
    rw [AffineSpace.homOfVector_appTop_coord]
  obtain ⟨α, hα1, hα2⟩ := exists_iso_pullback_twist (K := K)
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

/-! ### The toric morphism of a toroidal chart -/

section Chart

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}

/-- The dual vectors `φ^* e_j^*` lie in the dual monoid of a cone mapped into the orthant. -/
private theorem proj_comp_mem_toricMonoid (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) (j : Fin n) :
    (LinearMap.proj j ∘ₗ φ : Module.Dual ℤ N) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ := by
  intro u hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
    (1 ⊗ₜ (LinearMap.proj j ∘ₗ φ))
  have h : ∀ u : ℝ ⊗[ℤ] N, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u (1 ⊗ₜ (LinearMap.proj j ∘ₗ φ)) =
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φ.baseChange ℝ u) (1 ⊗ₜ LinearMap.proj j) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [h]
  exact hmaps hu j

/-- The morphism `X_σ → 𝔸^n` of a toroidal chart is the morphism with coordinates
`χ^{φ^* e_j^*}`. -/
private theorem toricMorphism_comp_eq_Xphi {k : Type u} [Field k] (σ : Set (ℝ ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hμσ : ∀ j : ULift.{u} (Fin n), (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ) :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩) =
      Xphi (K := k)
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)
        (fun j : ULift.{u} (Fin n) => (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N)) hμσ := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.homOfVector_over, Xphi_over]
    unfold toricMorphism
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    simp
  · intro j
    rw [Scheme.Hom.comp_appTop, Xphi_coord]
    show (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps).appTop
      ((AffineSpace.homOfVector _ _).appTop _) = _
    rw [AffineSpace.homOfVector_appTop_coord]
    unfold toricMorphism
    rw [appTop_specMap_inv]
    congr 1
    refine Subtype.ext ?_
    refine AddMonoidAlgebra.mapDomain_single.trans ?_
    show _ = AddMonoidAlgebra.of' k _ _
    rw [AddMonoidAlgebra.of'_apply]
    rfl

/-- The torus twist for the toric model of a toroidal chart. -/
private theorem chart_twist {k : Type u} [Field k] [CharZero k]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφ : Function.Surjective (φ.baseChange ℚ))
    (hμσ : ∀ j : ULift.{u} (Fin n), (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)))
    (Xc : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
    (hXc : Xc = Xphi (K := k)
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)))
      (fun j : ULift.{u} (Fin n) => (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N)) hμσ) :
    ∀ {V₃ : Scheme.{u}} (sV : V₃ ⟶ Spec (.of k)) (_ : Mori.IsNormalVariety k sV)
      [IsAffine V₃] (v : V₃) (_ : IsClosed ({v} : Set V₃)) (ζ ζ' : Fin n → Γ(V₃, ⊤))
      (u : Fin n → Γ(V₃, ⊤)ˣ) (_ : ∀ j, ζ' j = u j * ζ j),
      ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V₃) (v₁ : V₁)
        (α : pullback Xc (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ j.down)) ≅
          pullback Xc (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ' j.down))),
        Mori.IsNormalVariety k (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
        e.base v₁ = v ∧ α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        α.hom.base ⁻¹'
          ((pullback.fst Xc (e ≫ AffineSpace.homOfVector sV
            (fun j : ULift.{u} (Fin n) => ζ' j.down))).base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
              Set _)) =
          (pullback.fst Xc (e ≫ AffineSpace.homOfVector sV
            (fun j : ULift.{u} (Fin n) => ζ j.down))).base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
              Set _) := by
  subst hXc
  intro V₃ sV hV _ v hv ζ ζ' u hζ
  have key := torusTwist (K := k) (𝕜 := ℝ) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    hσ hσs φ hφ (fun j => LinearMap.proj j ∘ₗ φ) (fun j n => rfl)
    (fun j => hμσ ⟨j⟩) sV hV v hv ζ ζ' u hζ
  exact key

end Chart

/-! ### Ideal sheaves on affine schemes -/

private theorem map_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (K : X.IdealSheafData) :
    Scheme.IdealSheafData.equivOfIsAffine (K.map f) =
      (Scheme.IdealSheafData.equivOfIsAffine K).comap f.appTop.hom := by
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  rfl

/-- The scheme-theoretic preimage of the closed subscheme of an affine scheme cut out by `I`,
under a morphism of affine schemes, is cut out by the extension of `I`. -/
private theorem comap_ofIdealTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap f =
      Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  apply le_antisymm
  · rw [(Scheme.IdealSheafData.map_gc f).le_iff_le]
    rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y)), map_ideal_top]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact Ideal.le_comap_map
  · rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
      ← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := X))]
    simp only [OrderRingIso.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [Ideal.map_le_iff_le_comap]
    have h := Scheme.IdealSheafData.le_map_comap (J := Scheme.IdealSheafData.ofIdealTop I) (f := f)
    have h2 := (map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := Y))).2 h
    rw [map_ideal_top, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h2
    simpa using h2

private theorem comap_ofIdealTop_span {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (a : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap f =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop a}) := by
  rw [comap_ofIdealTop, Ideal.map_span, Set.image_singleton]

/-- Two sections with the same scheme-theoretic preimage ideal differ by a unit. -/
private theorem exists_unit_of_comap_eq {X Y₁ Y₂ : Scheme.{u}} [IsAffine X] [IsAffine Y₁]
    [IsAffine Y₂] [IsDomain Γ(X, ⊤)] (r : X ⟶ Y₁) (r₁ : X ⟶ Y₂) (a : Γ(Y₁, ⊤)) (a₁ : Γ(Y₂, ⊤))
    (h : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap r =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a₁})).comap r₁) :
    ∃ u : Γ(X, ⊤)ˣ, r.appTop a = u * r₁.appTop a₁ := by
  rw [comap_ofIdealTop_span, comap_ofIdealTop_span,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  have h2 := EquivLike.injective (Scheme.IdealSheafData.equivOfIsAffine (X := X)).symm h
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h2
  exact ⟨u⁻¹, by rw [← hu]; simp [mul_comm, mul_assoc]⟩

/-! ### Zero loci and pullback -/

private theorem mem_zeroLocus_image_iff {X Y : Scheme.{u}} (g : X ⟶ Y) (s : Set Γ(Y, ⊤)) (x : X) :
    x ∈ X.zeroLocus (g.appTop.hom '' s) ↔ g.base x ∈ Y.zeroLocus s := by
  simp only [Scheme.mem_zeroLocus_iff, Set.forall_mem_image]
  refine forall_congr' fun a => forall_congr' fun _ => not_congr ?_
  exact (SetLike.ext_iff.1 (Scheme.preimage_basicOpen g a) x).symm

/-! ### snc charts and étale morphisms -/

/-- Pulling an snc chart back along an étale morphism of affine varieties. -/
private theorem isSNCChart_comp_etale {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V₁ : Scheme.{u}} {q₁ : V₁ ⟶ B} {b₁ : V₁}
    {n : ℕ} {z₁ : Fin n → Γ(V₁, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (h : IsSNCChart sB D b q₁ b₁ z₁ i) {V₂ : Scheme.{u}} (e : V₂ ⟶ V₁) [Etale e] [IsAffine V₂]
    (b₂ : V₂) (hb : e.base b₂ = b₁)
    (hvar : AlgebraicGeometry.IsVariety k ((e ≫ q₁) ≫ sB)) :
    IsSNCChart sB D b (e ≫ q₁) b₂ (fun j => e.appTop (z₁ j)) i := by
  haveI := h.isAffine
  haveI := h.etale
  refine ⟨inferInstance, hvar, inferInstance, ?_, ?_, ?_, h.injective, ?_, ?_⟩
  · show q₁.base (e.base b₂) = b
    rw [hb]; exact h.base_apply
  · have key : AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
        (fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)) =
        e ≫ AffineSpace.homOfVector (q₁ ≫ sB) (fun j : ULift.{u} (Fin n) => z₁ j.down) := by
      rw [AffineSpace.comp_homOfVector, Category.assoc]
      rfl
    rw [key]
    haveI := h.smooth
    infer_instance
  · have : Set.range (fun j => e.appTop (z₁ j)) = e.appTop.hom '' Set.range z₁ :=
      Set.range_comp (e.appTop.hom) z₁
    rw [this, mem_zeroLocus_image_iff, hb]
    exact h.mem_zeroLocus
  · intro j
    rw [Scheme.IdealSheafData.comap_comp, h.comap_idealSheaf, comap_ofIdealTop_span]
  · have h1 : (e ≫ q₁).base ⁻¹' (D.supp : Set B) = e.base ⁻¹' (q₁.base ⁻¹' (D.supp : Set B)) := rfl
    rw [h1, h.preimage_supp]
    ext x
    have := mem_zeroLocus_image_iff e {∏ j, z₁ j} x
    rw [Set.image_singleton, map_prod] at this
    exact this.symm

/-! ### Closed points -/

/-- A point of a scheme étale over a scheme locally of finite type over a field, lying over a
closed point, is closed. -/
private theorem isClosed_singleton_of_etale {k : Type u} [Field k] {V B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] (q : V ⟶ B) [Etale q] (b : V)
    (hb : IsClosed ({q.base b} : Set B)) : IsClosed ({b} : Set V) := by
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : LocallyOfFiniteType (q ≫ sB) := inferInstance
  haveI := LocallyOfFiniteType.jacobsonSpace (q ≫ sB)
  haveI := LocallyOfFiniteType.jacobsonSpace sB
  have h1 : LocallyOfFiniteType (B.fromSpecResidueField (q.base b)) :=
    isClosed_singleton_iff_locallyOfFiniteType.1 hb
  have h2 : (q.residueFieldMap b).hom.FiniteType :=
    (MMP.Etale.stalkMap_structure q b).2.2.2.1.finiteType
  have h3 : LocallyOfFiniteType (Spec.map (q.residueFieldMap b)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact h2
  have h4 : LocallyOfFiniteType (V.fromSpecResidueField b ≫ q) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have := locallyOfFiniteType_of_comp (V.fromSpecResidueField b) q
  exact isClosed_singleton_iff_locallyOfFiniteType.2 this

/-! ### Affine open neighbourhoods in normal schemes -/

private theorem exists_affineOpen_normalVariety {k : Type u} [Field k] {P : Scheme.{u}}
    (sP : P ⟶ Spec (.of k)) [LocallyOfFiniteType sP] [IsNormal P] (b : P) :
    ∃ O : P.Opens, b ∈ O ∧ IsAffineOpen O ∧ Mori.IsNormalVariety k (O.ι ≫ sP) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian sP
  obtain ⟨⟨U, hU, hUint, -⟩, -⟩ :=
    MMP.exists_opens_connectedComponents_isIntegral_of_isNormal (X := P)
  have hbU : b ∈ U (ConnectedComponents.mk b) := by
    rw [← SetLike.mem_coe, hU]; rfl
  obtain ⟨O, hOaff, hbO, hOU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Scheme.isBasis_affineOpens P) hbU
  have hOaff' : IsAffineOpen O := hOaff
  haveI : IsAffine (Scheme.Opens.toScheme O) := hOaff'
  haveI : IsIntegral (U (ConnectedComponents.mk b)) := (hUint _).1
  haveI : Nonempty (Scheme.Opens.toScheme O) := ⟨⟨b, hbO⟩⟩
  haveI : IsIntegral (Scheme.Opens.toScheme O) :=
    isIntegral_of_isOpenImmersion (P.homOfLE hOU)
  haveI : IsNormal (Scheme.Opens.toScheme O) := isNormal_open O
  have hsep : IsSeparated (Scheme.Opens.ι O ≫ sP) := inferInstance
  have hlft : LocallyOfFiniteType (Scheme.Opens.ι O ≫ sP) := inferInstance
  have hqc : QuasiCompact (Scheme.Opens.ι O ≫ sP) := inferInstance
  exact ⟨O, hbO, hOaff', (Mori.isVariety_iff k _).2 ⟨inferInstance, hsep, hlft, hqc⟩, inferInstance⟩

/-! ### Base change of étale morphisms -/

private theorem etale_of_baseChange {X B V V₂ W W' : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (ψ : V₂ ⟶ V) (q₂ : V₂ ⟶ B) (hq : ψ ≫ q = q₂) (p : W ⟶ pullback f q) [Etale p]
    (π : W' ⟶ W) (ρ : W' ⟶ V₂) (h : IsPullback π ρ (p ≫ pullback.snd f q) ψ)
    (p₂ : W' ⟶ pullback f q₂) (h₁ : p₂ ≫ pullback.fst f q₂ = π ≫ p ≫ pullback.fst f q)
    (h₂ : p₂ ≫ pullback.snd f q₂ = ρ) : Etale p₂ := by
  subst hq
  let m : pullback f (ψ ≫ q) ⟶ pullback f q :=
    pullback.lift (pullback.fst f (ψ ≫ q)) (pullback.snd f (ψ ≫ q) ≫ ψ) (by
      rw [pullback.condition, Category.assoc])
  have hm1 : m ≫ pullback.fst f q = pullback.fst f (ψ ≫ q) := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd f q = pullback.snd f (ψ ≫ q) ≫ ψ := pullback.lift_snd _ _ _
  have hright : IsPullback (pullback.snd f (ψ ≫ q)) m ψ (pullback.snd f q) := by
    have hbig : IsPullback (m ≫ pullback.fst f q) (pullback.snd f (ψ ≫ q)) f (ψ ≫ q) := by
      rw [hm1]; exact (IsPullback.of_hasPullback f (ψ ≫ q))
    exact (IsPullback.of_right hbig hm2 (IsPullback.of_hasPullback f q)).flip
  have hw : p₂ ≫ m = π ≫ p := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm1, h₁, Category.assoc]
    · rw [Category.assoc, hm2, ← Category.assoc, h₂, Category.assoc]
      exact h.w.symm
  have h1 : IsPullback (p₂ ≫ pullback.snd f (ψ ≫ q)) π ψ (p ≫ pullback.snd f q) := by
    rw [h₂]; exact h.flip
  have hsq : IsPullback π p₂ p m := (IsPullback.of_right h1 hw hright).flip
  exact MorphismProperty.of_isPullback hsq ‹Etale p›

private theorem congrHom_snd {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g g' : Y ⟶ Z} (h : g = g') :
    (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.snd f g' = pullback.snd f g := by
  subst h; simp

private theorem congrHom_fst {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g g' : Y ⟶ Z} (h : g = g') :
    (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.fst f g' = pullback.fst f g := by
  subst h; simp

private theorem homOfVector_congr {ι : Type u} {S X : Scheme.{u}} {s s' : X ⟶ S}
    {v v' : ι → Γ(X, ⊤)} (h : s = s') (hv : v = v') :
    AffineSpace.homOfVector s v = AffineSpace.homOfVector s' v' := by
  subst h; subst hv; rfl

/-! ### The re-basing argument -/

/-- The core of the re-basing argument, for an arbitrary morphism `Xc : S₀ ⟶ 𝔸^n` from a normal
scheme for which the torus twist holds. -/
private theorem exists_rebase_core {k : Type u} [Field k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB)) (hx : x ∈ closedPoints X)
    {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ f.base x ∈ E.support}}
    (hsnc : IsSNCChart sB DB (f.base x) q b' z i)
    {S₀ : Scheme.{u}} [IsNormal S₀] (Xc : S₀ ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
    (Dtor : Set S₀)
    (htw : ∀ {V₃ : Scheme.{u}} (sV : V₃ ⟶ Spec (.of k)) (_ : Mori.IsNormalVariety k sV)
      [IsAffine V₃] (v : V₃) (_ : IsClosed ({v} : Set V₃)) (ζ ζ' : Fin n → Γ(V₃, ⊤))
      (u : Fin n → Γ(V₃, ⊤)ˣ) (_ : ∀ j, ζ' j = u j * ζ j),
      ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V₃) (v₁ : V₁)
        (α : pullback Xc (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ j.down)) ≅
          pullback Xc (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ' j.down))),
        Mori.IsNormalVariety k (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
        e.base v₁ = v ∧ α.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        α.hom.base ⁻¹'
          ((pullback.fst Xc (e ≫ AffineSpace.homOfVector sV
            (fun j : ULift.{u} (Fin n) => ζ' j.down))).base ⁻¹' Dtor) =
          (pullback.fst Xc (e ≫ AffineSpace.homOfVector sV
            (fun j : ULift.{u} (Fin n) => ζ j.down))).base ⁻¹' Dtor)
    {W : Scheme.{u}} (p : W ⟶ pullback f q) [Etale p] (w : W)
    (hw1 : (p ≫ pullback.fst f q).base w = x) (hw2 : (p ≫ pullback.snd f q).base w = b')
    (c : W ⟶ pullback Xc (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down))
    (hcs : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q)
    [Etale c]
    (hpre : (p ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X) =
      (c ≫ pullback.fst _ _).base ⁻¹' Dtor)
    {V₁ : Scheme.{u}} (q₁ : V₁ ⟶ B) (b₁ : V₁) (z₁ : Fin n → Γ(V₁, ⊤))
    (h₁ : IsSNCChart sB DB (f.base x) q₁ b₁ z₁ i) :
    ∃ (V₂ : Scheme.{u}) (e : V₂ ⟶ V₁) (b₂ : V₂) (W₂ : Scheme.{u})
      (p₂ : W₂ ⟶ pullback f (e ≫ q₁)) (w₂ : W₂)
      (cc : W₂ ⟶ pullback Xc
        (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB) fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down))),
      Etale e ∧ e.base b₂ = b₁ ∧
      IsSNCChart sB DB (f.base x) (e ≫ q₁) b₂ (fun j => e.appTop (z₁ j)) i ∧
      Etale p₂ ∧ (p₂ ≫ pullback.fst f (e ≫ q₁)).base w₂ = x ∧
      (p₂ ≫ pullback.snd f (e ≫ q₁)).base w₂ = b₂ ∧
      AlgebraicGeometry.IsVariety k (p₂ ≫ pullback.snd f (e ≫ q₁) ≫ (e ≫ q₁) ≫ sB) ∧
      Etale cc ∧ cc ≫ pullback.snd _ _ = p₂ ≫ pullback.snd f (e ≫ q₁) ∧
      (p₂ ≫ pullback.fst f (e ≫ q₁)).base ⁻¹' (DX.supp : Set X) =
        (cc ≫ pullback.fst _ _).base ⁻¹' Dtor := by
  classical
  have hXvar : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  haveI : LocallyOfFiniteType (f ≫ sB) := hXvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI hsmB : Smooth sB := (Mori.isSmoothScheme_iff sB).1 hB.isSmoothScheme
  haveI : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal B := isNormal_of_smooth sB
  haveI := h₁.isAffine
  haveI := hsnc.isAffine
  haveI := h₁.etale
  haveI := hsnc.etale
  haveI : IsNormal V₁ := isNormal_of_etale q₁
  have hfx : IsClosed ({f.base x} : Set B) :=
    (MMP.closedPoints_of_locallyOfFiniteType_field k).2.2 (f ≫ sB) sB f rfl x hx
  have hb₁ : IsClosed ({b₁} : Set V₁) :=
    isClosed_singleton_of_etale sB q₁ b₁ (by rw [h₁.base_apply]; exact hfx)
  -- a point of `V ×_B V₁` over `(b', b₁)` and an affine normal neighbourhood `V₃`
  obtain ⟨bP, hbP1, hbP2⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := q₁) b' b₁
    (hsnc.base_apply.trans h₁.base_apply.symm)
  let sP : pullback q q₁ ⟶ Spec (.of k) := pullback.snd q q₁ ≫ q₁ ≫ sB
  haveI : LocallyOfFiniteType sP := inferInstance
  haveI : IsNormal (pullback q q₁) := isNormal_of_etale (pullback.snd q q₁)
  obtain ⟨O, hbO, hOaff, hOvar⟩ := exists_affineOpen_normalVariety sP bP
  haveI : IsAffine O.toScheme := hOaff
  haveI : IsIntegral O.toScheme := hOvar.1.toIsIntegral
  let r : O.toScheme ⟶ V := O.ι ≫ pullback.fst q q₁
  let r₁ : O.toScheme ⟶ V₁ := O.ι ≫ pullback.snd q q₁
  let b₃ : O.toScheme := ⟨bP, hbO⟩
  have hrr : r ≫ q = r₁ ≫ q₁ := by
    simp only [r, r₁, Category.assoc, pullback.condition]
  have hr_b : r.base b₃ = b' := hbP1
  have hr₁_b : r₁.base b₃ = b₁ := hbP2
  have hu : ∀ j, ∃ u : Γ(O.toScheme, ⊤)ˣ, r.appTop (z j) = u * r₁.appTop (z₁ j) := by
    intro j
    apply exists_unit_of_comap_eq r r₁ (z j) (z₁ j)
    rw [← hsnc.comap_idealSheaf j, ← h₁.comap_idealSheaf j,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hrr]
  choose u hu using hu
  have hclosed₃ : IsClosed ({b₃} : Set O.toScheme) :=
    isClosed_singleton_of_etale (q₁ ≫ sB) r₁ b₃ (by rw [hr₁_b]; exact hb₁)
  obtain ⟨V₂, e₄, b₂, α, hnorm, haff, het, hcl, hbase, hα1, hα2⟩ :=
    htw (O.ι ≫ sP) hOvar b₃ hclosed₃ (fun j => r₁.appTop (z₁ j)) (fun j => r.appTop (z j)) u hu
  haveI := haff
  haveI := het
  let e : V₂ ⟶ V₁ := e₄ ≫ r₁
  let ψ : V₂ ⟶ V := e₄ ≫ r
  have hq : ψ ≫ q = e ≫ q₁ := by simp only [ψ, e, Category.assoc, hrr]
  haveI : Etale e := inferInstance
  have heb : e.base b₂ = b₁ := by
    show r₁.base (e₄.base b₂) = b₁
    rw [hbase]; exact hr₁_b
  have hψb : ψ.base b₂ = b' := by
    show r.base (e₄.base b₂) = b'
    rw [hbase]; exact hr_b
  have hsV : O.ι ≫ sP = r ≫ q ≫ sB := by
    show O.ι ≫ pullback.snd q q₁ ≫ q₁ ≫ sB = (O.ι ≫ pullback.fst q q₁) ≫ q ≫ sB
    rw [Category.assoc, ← Category.assoc (pullback.snd q q₁), ← pullback.condition,
      Category.assoc]
  have hvar : AlgebraicGeometry.IsVariety k ((e ≫ q₁) ≫ sB) := by
    have h := hnorm.1
    have : e₄ ≫ O.ι ≫ sP = (e ≫ q₁) ≫ sB := by
      simp only [sP, e, r₁, Category.assoc]
    rwa [this] at h
  have hsnc' := isSNCChart_comp_etale h₁ e b₂ heb hvar
  -- the base change of `W` along `ψ`
  let gW : W ⟶ V := p ≫ pullback.snd f q
  have hcond : (pullback.fst gW ψ ≫ p ≫ pullback.fst f q) ≫ f =
      pullback.snd gW ψ ≫ e ≫ q₁ := by
    calc (pullback.fst gW ψ ≫ p ≫ pullback.fst f q) ≫ f
        = pullback.fst gW ψ ≫ p ≫ (pullback.fst f q ≫ f) := by simp only [Category.assoc]
      _ = pullback.fst gW ψ ≫ p ≫ pullback.snd f q ≫ q := by rw [pullback.condition]
      _ = (pullback.fst gW ψ ≫ gW) ≫ q := by simp only [gW, Category.assoc]
      _ = (pullback.snd gW ψ ≫ ψ) ≫ q := by rw [pullback.condition]
      _ = pullback.snd gW ψ ≫ e ≫ q₁ := by rw [Category.assoc, hq]
  let p₂ : pullback gW ψ ⟶ pullback f (e ≫ q₁) :=
    pullback.lift (pullback.fst gW ψ ≫ p ≫ pullback.fst f q) (pullback.snd gW ψ) hcond
  have hp₂1 : p₂ ≫ pullback.fst f (e ≫ q₁) = pullback.fst gW ψ ≫ p ≫ pullback.fst f q :=
    pullback.lift_fst _ _ _
  have hp₂2 : p₂ ≫ pullback.snd f (e ≫ q₁) = pullback.snd gW ψ := pullback.lift_snd _ _ _
  haveI hetp₂ : Etale p₂ :=
    etale_of_baseChange f q ψ (e ≫ q₁) hq p (pullback.fst gW ψ) (pullback.snd gW ψ)
      (IsPullback.of_hasPullback gW ψ) p₂ hp₂1 hp₂2
  -- the twisted morphism to the toric model
  have hG' : e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
      (fun j : ULift.{u} (Fin n) => r.appTop (z j.down)) =
      ψ ≫ AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) => z j.down) := by
    rw [AffineSpace.comp_homOfVector, hsV, Category.assoc, AffineSpace.comp_homOfVector]
    exact homOfVector_congr (by simp only [ψ, r, Category.assoc]) rfl
  have hG : e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
      (fun j : ULift.{u} (Fin n) => r₁.appTop (z₁ j.down)) =
      AffineSpace.homOfVector ((e ≫ q₁) ≫ sB) (fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)) := by
    rw [AffineSpace.comp_homOfVector]
    exact homOfVector_congr (by simp only [sP, e, r₁, Category.assoc]) rfl
  have hc₃cond : (pullback.fst gW ψ ≫ c ≫ pullback.fst Xc
        (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down)) ≫ Xc =
      pullback.snd gW ψ ≫ e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
        (fun j : ULift.{u} (Fin n) => r.appTop (z j.down)) := by
    rw [hG']
    calc (pullback.fst gW ψ ≫ c ≫ pullback.fst Xc
          (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down)) ≫ Xc
        = pullback.fst gW ψ ≫ c ≫ (pullback.fst Xc
          (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down) ≫ Xc) := by
          simp only [Category.assoc]
      _ = pullback.fst gW ψ ≫ c ≫ pullback.snd Xc
          (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down) ≫
            AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down := by
          rw [pullback.condition]
      _ = (pullback.fst gW ψ ≫ gW) ≫
            AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down := by
          rw [← Category.assoc c, hcs]; simp only [gW, Category.assoc]
      _ = _ := by rw [pullback.condition, Category.assoc]
  let c₃ := pullback.lift (pullback.fst gW ψ ≫ c ≫ pullback.fst Xc
        (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down))
      (pullback.snd gW ψ) hc₃cond
  have hc₃1 : c₃ ≫ pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
        (fun j : ULift.{u} (Fin n) => r.appTop (z j.down))) =
      pullback.fst gW ψ ≫ c ≫ pullback.fst Xc
        (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down) :=
    pullback.lift_fst _ _ _
  have hc₃2 : c₃ ≫ pullback.snd Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
        (fun j : ULift.{u} (Fin n) => r.appTop (z j.down))) = pullback.snd gW ψ :=
    pullback.lift_snd _ _ _
  haveI hetc₃ : Etale c₃ :=
    etale_of_baseChange Xc (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) => z j.down)
      ψ _ hG'.symm c (pullback.fst gW ψ) (pullback.snd gW ψ)
      (by rw [hcs]; exact IsPullback.of_hasPullback gW ψ) c₃ hc₃1 hc₃2
  obtain ⟨cc, hccdef⟩ : ∃ cc : pullback gW ψ ⟶ pullback Xc
      (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
        fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)),
      cc = c₃ ≫ α.inv ≫ (pullback.congrHom (rfl : Xc = Xc) hG).hom := ⟨_, rfl⟩
  have hα1' : α.inv ≫ pullback.snd Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
      (fun j : ULift.{u} (Fin n) => r₁.appTop (z₁ j.down))) =
      pullback.snd Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
      (fun j : ULift.{u} (Fin n) => r.appTop (z j.down))) := by
    rw [← hα1, Iso.inv_hom_id_assoc]
  have hcc_snd : cc ≫ pullback.snd Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
      fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)) = pullback.snd gW ψ := by
    rw [hccdef]
    simp only [Category.assoc]
    rw [congrHom_snd hG, hα1', hc₃2]
  haveI hetcc : Etale cc := by rw [hccdef]; infer_instance
  have hαinv : ∀ y, α.hom.base (α.inv.base y) = y := fun y => by
    have := congrArg (fun g => g.base y) α.inv_hom_id
    simpa using this
  have hpreimage : (p₂ ≫ pullback.fst f (e ≫ q₁)).base ⁻¹' (DX.supp : Set X) =
      (cc ≫ pullback.fst Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
        fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down))).base ⁻¹' Dtor := by
    have e1 : cc ≫ pullback.fst Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
        fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)) =
        c₃ ≫ α.inv ≫ pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
          (fun j : ULift.{u} (Fin n) => r₁.appTop (z₁ j.down))) := by
      rw [hccdef]
      simp only [Category.assoc]
      rw [congrHom_fst hG]
    have e2 : α.inv.base ⁻¹' ((pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
          (fun j : ULift.{u} (Fin n) => r₁.appTop (z₁ j.down)))).base ⁻¹' Dtor) =
        (pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
          (fun j : ULift.{u} (Fin n) => r.appTop (z j.down)))).base ⁻¹' Dtor := by
      rw [← hα2]
      ext y
      simp only [Set.mem_preimage]
      rw [hαinv]
    rw [e1, hp₂1]
    show (pullback.fst gW ψ).base ⁻¹' ((p ≫ pullback.fst f q).base ⁻¹' (DX.supp : Set X)) =
      c₃.base ⁻¹' (α.inv.base ⁻¹' ((pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
          (fun j : ULift.{u} (Fin n) => r₁.appTop (z₁ j.down)))).base ⁻¹' Dtor))
    rw [e2, hpre]
    show _ = (c₃ ≫ pullback.fst Xc (e₄ ≫ AffineSpace.homOfVector (O.ι ≫ sP)
          (fun j : ULift.{u} (Fin n) => r.appTop (z j.down)))).base ⁻¹' Dtor
    rw [hc₃1]
    rfl
  -- normality of the base change of `W`
  haveI : Smooth (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
      fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)) := hsnc'.smooth
  haveI : Smooth (pullback.fst Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
      fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _).flip ‹_›
  haveI : IsNormal (pullback Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
      fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down))) :=
    isNormal_of_smooth (pullback.fst Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
      fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down)))
  haveI : IsNormal (pullback gW ψ) := isNormal_of_etale cc
  haveI : LocallyOfFiniteType gW := inferInstanceAs (LocallyOfFiniteType (p ≫ pullback.snd f q))
  haveI : LocallyOfFiniteType (pullback.snd gW ψ ≫ (e ≫ q₁) ≫ sB) := inferInstance
  -- a point of the base change over `(w, b₂)`
  obtain ⟨w₂, hw₂1, hw₂2⟩ := Scheme.Pullback.exists_preimage_pullback (f := gW) (g := ψ) w b₂
    (hw2.trans hψb.symm)
  obtain ⟨O₂, hwO₂, hO₂aff, hO₂var⟩ :=
    exists_affineOpen_normalVariety (pullback.snd gW ψ ≫ (e ≫ q₁) ≫ sB) w₂
  haveI : IsAffine O₂.toScheme := hO₂aff
  refine ⟨V₂, e, b₂, O₂.toScheme, O₂.ι ≫ p₂, ⟨w₂, hwO₂⟩, O₂.ι ≫ cc, inferInstance, heb, hsnc',
    inferInstance, ?_, ?_, ?_, inferInstance, ?_, ?_⟩
  · show (p₂ ≫ pullback.fst f (e ≫ q₁)).base w₂ = x
    rw [hp₂1]
    show (p ≫ pullback.fst f q).base ((pullback.fst gW ψ).base w₂) = x
    rw [hw₂1]; exact hw1
  · show (p₂ ≫ pullback.snd f (e ≫ q₁)).base w₂ = b₂
    rw [hp₂2]; exact hw₂2
  · have h : (O₂.ι ≫ p₂) ≫ pullback.snd f (e ≫ q₁) ≫ (e ≫ q₁) ≫ sB =
        O₂.ι ≫ pullback.snd gW ψ ≫ (e ≫ q₁) ≫ sB := by
      rw [Category.assoc, ← Category.assoc p₂, hp₂2]
    rw [h]
    exact hO₂var.1
  · rw [Category.assoc O₂.ι cc, hcc_snd, Category.assoc O₂.ι p₂, hp₂2]
  · show O₂.ι.base ⁻¹' ((p₂ ≫ pullback.fst f (e ≫ q₁)).base ⁻¹' (DX.supp : Set X)) =
      O₂.ι.base ⁻¹' ((cc ≫ pullback.fst Xc (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
        fun j : ULift.{u} (Fin n) => e.appTop (z₁ j.down))).base ⁻¹' Dtor)
    rw [hpreimage]

end ChartRebase

/-- Let `c` be a toroidal chart of `f : X ⟶ B` with respect to `(D_X, D_B)` at a closed point `x`,
and let `(q₁, b₁, z₁, c.i)` be an snc chart of `(B, D_B)` at `f x` with the same number of
coordinates and the same labelling as the snc chart of `c`. Then there are an étale
`e : V₂ ⟶ V₁`, a point `b₂ ↦ b₁` and a toroidal chart of `f` at `x` with snc chart
`(e ≫ q₁, b₂, z₁ ∘ e, c.i)` and the same cone `(c.σ, c.φ)` as `c`: its remaining data `W`, `p`,
`w`, `cc` satisfy the conditions of `ToroidalChart`. -/
@[mmp "lem_tsr_tor_chart_rebase"]
public theorem ToroidalChart.exists_rebase {k : Type u} [Field k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB)) (hx : x ∈ closedPoints X)
    (c : ToroidalChart sB DB f DX x) {V₁ : Scheme.{u}} (q₁ : V₁ ⟶ B) (b₁ : V₁)
    (z₁ : Fin c.n → Γ(V₁, ⊤)) (h₁ : IsSNCChart sB DB (f.base x) q₁ b₁ z₁ c.i) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    ∃ (V₂ : Scheme.{u}) (e : V₂ ⟶ V₁) (b₂ : V₂) (W : Scheme.{u}) (p : W ⟶ pullback f (e ≫ q₁))
      (w : W)
      (cc : W ⟶ pullback
        (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
            (fun _ _ => rfl) c.mapsTo ≫
          AffineSpace.homOfVector
            (Spec.map (CommRingCat.ofHom (algebraMap k _)))
            (fun j : ULift.{u} (Fin c.n) =>
              (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
                classical
                rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
                rw [AddMonoidAlgebra.coeff_single]
                refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
                simp only [Finset.coe_singleton, Set.singleton_subset_iff]
                exact fun _ hu => hu j.down⟩))
        (AffineSpace.homOfVector ((e ≫ q₁) ≫ sB)
          fun j : ULift.{u} (Fin c.n) ↦ e.appTop (z₁ j.down))),
      Etale e ∧ e.base b₂ = b₁ ∧
      IsSNCChart sB DB (f.base x) (e ≫ q₁) b₂ (fun j ↦ e.appTop (z₁ j)) c.i ∧
      Etale p ∧ (p ≫ pullback.fst f (e ≫ q₁)).base w = x ∧
      (p ≫ pullback.snd f (e ≫ q₁)).base w = b₂ ∧
      AlgebraicGeometry.IsVariety k (p ≫ pullback.snd f (e ≫ q₁) ≫ (e ≫ q₁) ≫ sB) ∧
      Etale cc ∧ cc ≫ pullback.snd _ _ = p ≫ pullback.snd f (e ≫ q₁) ∧
      (p ≫ pullback.fst f (e ≫ q₁)).base ⁻¹' (DX.supp : Set X) =
        (cc ≫ pullback.fst _ _).base ⁻¹'
          ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            c.σ).support : Set _) := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  have hμσ : ∀ j : ULift.{u} (Fin c.n), (LinearMap.proj j.down ∘ₗ c.φ : Module.Dual ℤ c.N) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
    fun j => ChartRebase.proj_comp_mem_toricMonoid _ c.φ c.mapsTo j.down
  have hXc := ChartRebase.toricMorphism_comp_eq_Xphi (k := k) (c.σ : Set (ℝ ⊗[ℤ] c.N)) c.φ
    c.mapsTo hμσ
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id
      c.isRationalPolyhedral c.salient
  haveI := c.etale_p
  haveI := c.etale_c
  exact ChartRebase.exists_rebase_core hB hX hx c.isSNCChart _ _
    (ChartRebase.chart_twist c.isRationalPolyhedral c.salient c.φ c.surjective hμσ _ hXc)
    c.p c.w c.fst_apply c.snd_apply c.c c.c_snd c.preimage_supp q₁ b₁ z₁ h₁

end MMP
