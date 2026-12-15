module
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toric.Boundary.FacePreimage
public import MMP.AlgebraicGeometry.Toric.PointClosedOrbit

/-!
# Toroidal charts centred on the closed orbit

Let `f : X ⟶ B` be a morphism of schemes and `x : X` a point, and let
`c : ToroidalChart sB DB f DX x` be a toroidal chart of `f` at `x`, with snc chart
`(c.V, c.q, c.b', c.z, c.i)`, lattice `c.N`, cone `c.σ`, homomorphism `c.φ` and data
`(c.W, c.p, c.w, c.c)`. Then there is a toroidal chart of `f` at `x` with the same snc chart, the
same lattice and the same homomorphism `c.φ`, whose cone is an exposed face `τ` of `c.σ`, and in
which the image of the base point in the affine toric variety $X_τ$ lies on the closed orbit
$V(𝔪_τ)$, the zero locus of `orbitIdeal`.

The image of `c.w` in $X_σ$ lies in $V(𝔪_τ) ⊆ X_τ$ for the face $τ = σ ∩ m^⊥$ of some $m ∈ P_σ$,
and $X_τ ⊆ X_σ$ is open with $∂X_σ ∩ X_τ = ∂X_τ$; restricting `c.W` to the preimage of
$X_τ ×_{𝔸^k} V$ gives the new chart.

## Main results

* `ToroidalChart.exists_face_mem_zeroLocus_orbitIdeal`: a toroidal chart has a face `τ` of its cone
  and a toroidal chart with cone `τ` whose base point maps to the closed orbit of $X_τ$.

## Implementation notes

* A toroidal chart is data (`ToroidalChart`), and the identity of the snc chart, lattice and
  homomorphism of the new chart with those of the given one would be an equation between
  dependently typed fields. The conclusion therefore lists the fields of the new chart directly:
  its snc chart, lattice and homomorphism are those of `c`, its cone is `τ`, and the existential
  provides the remaining data `W`, `p`, `w`, `cc` together with the conditions of `ToroidalChart`,
  in the form of its fields. The chart itself is assembled from them by the anonymous constructor
  of `ToroidalChart`; that `τ` is again a strictly convex rational polyhedral cone is
  `PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient`.
* The face condition is `PointedCone.IsExposedFaceOf` for the evaluation pairing. The inclusion
  `τ ≤ c.σ`, a consequence of it, is listed as well, because the toric morphism $X_τ → 𝔸^k$ of
  `c.φ` needs $φ_ℝ(τ) ⊆ ℝ^k_{≥0}$, which is obtained from $τ ⊆ σ$.
* $V(𝔪_τ)$ is `PrimeSpectrum.zeroLocus` of `orbitIdeal k ℝ _ τ τ` in $X_τ$ =
  `affineToricVariety k ℝ _ τ`, and the map to $X_τ$ is the first projection of the fibre product.
* The standing assumptions of Abramovich–Karu — `(B, DB)` an snc pair, `X` a normal variety, `DX`
  reduced and `x` a closed point — are not needed: the new chart is an open part of the old one,
  and they are omitted. The base field is an arbitrary field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Helpers

variable {R N N' : Type*} {M M' : Type u} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N']

/-- The toric morphism of a face composed with the toric morphism of `φ` is the toric morphism
of `φ` on the face. -/
private theorem toricMorphism_id_comp (k : Type*) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {τ σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[R] N).baseChange A) τ σ)
    (h2 : Set.MapsTo (φ.baseChange A) σ σ') (h3 : Set.MapsTo (φ.baseChange A) τ σ') :
    toricMorphism k A (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl) h1 ≫
      toricMorphism k A (p := p) (p' := p') φ ψ hφψ h2 =
    toricMorphism k A (p := p) (p' := p') φ ψ hφψ h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

/-- Restricting an étale morphism `c : W ⟶ X_σ ×_A V` to the preimage of the open
`X_τ ×_A V`, for an open immersion `j : X_τ ⟶ X_σ`. -/
private theorem exists_restrict_pullback {Xτ Xσ A V W : Scheme.{u}} (j : Xτ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (G : Xσ ⟶ A) (G' : Xτ ⟶ A) (hG : j ≫ G = G')
    (z : V ⟶ A) (c : W ⟶ pullback G z) [Etale c] (w : W) (s' : Xτ)
    (hs' : j.base s' = (c ≫ pullback.fst G z).base w) :
    ∃ (W' : Scheme.{u}) (ι : W' ⟶ W) (cc : W' ⟶ pullback G' z) (w' : W'),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧ Etale cc ∧ ι.base w' = w ∧
      cc ≫ pullback.snd G' z = ι ≫ c ≫ pullback.snd G z ∧
      (cc ≫ pullback.fst G' z).base w' = s' ∧
      ∀ T : Set Xσ, (ι ≫ c ≫ pullback.fst G z).base ⁻¹' T =
        (cc ≫ pullback.fst G' z).base ⁻¹' (j.base ⁻¹' T) := by
  subst hG
  let J : pullback (j ≫ G) z ⟶ pullback G z :=
    pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _) (by simp [pullback.condition])
  have hJfst : J ≫ pullback.fst G z = pullback.fst _ _ ≫ j := by simp [J]
  have hJsnd : J ≫ pullback.snd G z = pullback.snd _ _ := by simp [J]
  have hT : IsPullback (pullback.fst (j ≫ G) z) J j (pullback.fst G z) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd G z) (v₂₂ := G) (h₃₁ := z) ?_ hJfst.symm
      (IsPullback.of_hasPullback G z)
    rw [hJsnd]
    exact IsPullback.of_hasPullback (j ≫ G) z
  haveI : IsOpenImmersion J :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hT inferInstance
  haveI : QuasiCompact J :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hT inferInstance
  obtain ⟨y, hy1, hy2⟩ := Scheme.Pullback.exists_preimage_pullback (f := j)
    (g := pullback.fst G z) s' (c.base w) hs'
  let e := hT.isoPullback
  have hy2' : (pullback.snd j (pullback.fst G z)).base y = c.base w := hy2
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ↑(pullback (j ≫ G) z),
      (pullback.fst (j ≫ G) z).base a = s' ∧ J.base a = c.base w := by
    refine ⟨e.inv.base y, ?_, ?_⟩
    · have h := hT.isoPullback_inv_fst
      rw [← hy1, ← h]
      rfl
    · have h := hT.isoPullback_inv_snd
      rw [← hy2', ← h]
      rfl
  obtain ⟨w', hw'1, hw'2⟩ := Scheme.Pullback.exists_preimage_pullback (f := J) (g := c) a w
    ha2
  refine ⟨pullback J c, pullback.snd J c, pullback.fst J c, w', inferInstance, inferInstance,
    inferInstance, hw'2, ?_, ?_, ?_⟩
  · rw [← hJsnd, ← Category.assoc, pullback.condition, Category.assoc]
  · rw [← ha1, ← hw'1]
    rfl
  · intro T
    have h : pullback.fst J c ≫ pullback.fst (j ≫ G) z ≫ j =
        pullback.snd J c ≫ c ≫ pullback.fst G z := by
      rw [← hJfst, ← Category.assoc, pullback.condition, Category.assoc]
    ext y
    have := congrArg (fun f => f.base y) h
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    simp only [Set.mem_preimage, Scheme.Hom.comp_base, TopCat.comp_app]
    rw [← this]

/-- A nonempty quasi-compact open subscheme of a variety is a variety. -/
private theorem isVariety_comp_of_isOpenImmersion {k : Type u} [Field k] {W' W : Scheme.{u}}
    (ι : W' ⟶ W) [IsOpenImmersion ι] [QuasiCompact ι] (g : W ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k g] (w' : W') : AlgebraicGeometry.IsVariety k (ι ≫ g) := by
  haveI : Nonempty W' := ⟨w'⟩
  haveI : IsIntegral W' := isIntegral_of_isOpenImmersion ι
  exact AlgebraicGeometry.IsVariety.mk

/-- `exists_restrict_pullback` for a factorisation `G = φ ≫ G₀`. -/
private theorem exists_restrict_pullback' {Xτ Xσ Xo A V W : Scheme.{u}} (j : Xτ ⟶ Xσ)
    [IsOpenImmersion j] [QuasiCompact j] (φ : Xσ ⟶ Xo) (φ' : Xτ ⟶ Xo) (hφ : j ≫ φ = φ')
    (G₀ : Xo ⟶ A) (z : V ⟶ A) (c : W ⟶ pullback (φ ≫ G₀) z) [Etale c] (w : W) (s' : Xτ)
    (hs' : j.base s' = (c ≫ pullback.fst (φ ≫ G₀) z).base w) :
    ∃ (W' : Scheme.{u}) (ι : W' ⟶ W) (cc : W' ⟶ pullback (φ' ≫ G₀) z) (w' : W'),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧ Etale cc ∧ ι.base w' = w ∧
      cc ≫ pullback.snd (φ' ≫ G₀) z = ι ≫ c ≫ pullback.snd (φ ≫ G₀) z ∧
      (cc ≫ pullback.fst (φ' ≫ G₀) z).base w' = s' ∧
      ∀ T : Set Xσ, (ι ≫ c ≫ pullback.fst (φ ≫ G₀) z).base ⁻¹' T =
        (cc ≫ pullback.fst (φ' ≫ G₀) z).base ⁻¹' (j.base ⁻¹' T) :=
  exists_restrict_pullback j (φ ≫ G₀) (φ' ≫ G₀) (by rw [← hφ, Category.assoc]) z c w s' hs'

/-- The face `σ ∩ m^⊥` of a pointed cone `σ`, as a pointed cone. -/
private def faceCone {N M : Type*} [AddCommGroup N] [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (m : M) :
    _root_.PointedCone ℝ (ℝ ⊗[ℤ] N) where
  carrier := (σ : Set (ℝ ⊗[ℤ] N)) ∩
    {u | pairingBaseChange ℝ p.flip u ((1 : ℝ) ⊗ₜ[ℤ] m) = 0}
  add_mem' := fun {a b} ha hb => ⟨σ.add_mem ha.1 hb.1, by
    have h1 : pairingBaseChange ℝ p.flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    have h2 : pairingBaseChange ℝ p.flip b ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := hb.2
    change pairingBaseChange ℝ p.flip (a + b) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]⟩
  zero_mem' := ⟨σ.zero_mem, by
    change pairingBaseChange ℝ p.flip 0 ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem σ r ha.1, by
    have h1 : pairingBaseChange ℝ p.flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    change pairingBaseChange ℝ p.flip ((r : ℝ) • a) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_smul, LinearMap.smul_apply, h1, smul_zero]⟩

private theorem preimage_comp_base {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (T : Set Z) :
    (f ≫ g).base ⁻¹' T = f.base ⁻¹' (g.base ⁻¹' T) := rfl

end Helpers

/-- Let `c` be a toroidal chart of `f : X ⟶ B` with respect to `(DX, DB)` at `x`, with cone `c.σ`
and homomorphism `c.φ`. Then there are an exposed face `τ ≤ c.σ` and a toroidal chart of `f` at
`x` with the same snc chart, lattice and homomorphism `c.φ` and with cone `τ`: data `W`, `p`, `w`,
`cc` satisfying the conditions of `ToroidalChart`, such that the image of `w` in the affine toric
variety of `τ` lies in the zero locus of `orbitIdeal k ℝ _ τ τ`. -/
@[mmp "lem_tsr_wsc_face_chart"]
public theorem ToroidalChart.exists_face_mem_zeroLocus_orbitIdeal {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (hτσ : τ ≤ c.σ),
      PointedCone.IsExposedFaceOf
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) τ c.σ ∧
      ∃ (W : Scheme.{u}) (p : W ⟶ pullback f c.q) (w : W)
        (cc : W ⟶ pullback
          (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap
              (fun _ _ => rfl) (c.mapsTo.mono_left (SetLike.coe_subset_coe.mpr hτσ)) ≫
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
          (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down)),
        Etale p ∧ (p ≫ pullback.fst f c.q).base w = x ∧
        (p ≫ pullback.snd f c.q).base w = c.b' ∧
        AlgebraicGeometry.IsVariety k (p ≫ pullback.snd f c.q ≫ c.q ≫ sB) ∧
        Etale cc ∧ cc ≫ pullback.snd _ _ = p ≫ pullback.snd f c.q ∧
        (p ≫ pullback.fst f c.q).base ⁻¹' (DX.supp : Set X) =
          (cc ≫ pullback.fst _ _).base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
              τ).support : Set _) ∧
        (cc ≫ pullback.fst _ _).base w ∈
          PrimeSpectrum.zeroLocus
            (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
              (τ : Set (ℝ ⊗[ℤ] c.N)) (τ : Set (ℝ ⊗[ℤ] c.N)) : Set _) := by
  classical
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  haveI := c.etale_c
  haveI := c.isVariety
  have hpt := PointedCone.IsRationalPolyhedral.exists_mem_zeroLocus_orbitIdeal_toricMorphism_base_eq
      (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.isRationalPolyhedral
  let s0 := (c.c ≫ pullback.fst _ _).base c.w
  have hpt2 := hpt s0
  obtain ⟨m, hm, hrest⟩ := hpt2
  obtain ⟨s', hs'⟩ := hrest
  have hs'z := hs'.1
  have hs'eq := hs'.2
  let τ := faceCone (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ m
  have hτ : (τ : Set (ℝ ⊗[ℤ] c.N)) = (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
      {u | pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] m) = 0} := rfl
  have hτσ : τ ≤ c.σ := fun u hu => hu.1
  have hface : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) τ c.σ :=
    ⟨(1 : ℝ) ⊗ₜ[ℤ] m, hm, hτ⟩
  have hopen := (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
    (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
    c.isRationalPolyhedral hm).1
  have hbdry := PointedCone.IsRationalPolyhedral.preimage_toricMorphism_support_toricBoundary
    (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral
    c.salient hm hτ
  let j := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := LinearMap.id) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (σ := (τ : Set (ℝ ⊗[ℤ] c.N))) (σ' := (c.σ : Set (ℝ ⊗[ℤ] c.N)))
    (fun u hu => by rw [LinearMap.baseChange_id]; exact (hτ.le hu).1)
  haveI : IsOpenImmersion j := hopen
  haveI : QuasiCompact j := inferInstance
  have hmaps : Set.MapsTo (c.φ.baseChange ℝ) (τ : Set (ℝ ⊗[ℤ] c.N))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} :=
    c.mapsTo.mono_left (SetLike.coe_subset_coe.mpr hτσ)
  have hs'eq' : j.base s' = (c.c ≫ pullback.fst _ _).base c.w := hs'eq
  let φ₁ := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)))
    c.φ c.φ.dualMap (fun _ _ => rfl) c.mapsTo
  let φ₂ := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)))
    c.φ c.φ.dualMap (fun _ _ => rfl) hmaps
  have hφ : j ≫ φ₁ = φ₂ :=
    toricMorphism_id_comp k ℝ c.φ c.φ.dualMap (fun _ _ => rfl) _ c.mapsTo hmaps
  have key := exists_restrict_pullback' j φ₁ φ₂ hφ _ _ c.c c.w s' hs'eq'
  obtain ⟨W', ι, cc, w', hι, hqc, hcc, hιw, hsnd, hfst, hpre⟩ := key
  haveI := hι
  haveI := hqc
  haveI := hcc
  refine ⟨τ, hτσ, hface, W', ι ≫ c.p, w', cc, ?_, ?_, ?_, ?_, hcc, ?_, ?_, ?_⟩
  · haveI := c.etale_p
    infer_instance
  · rw [Category.assoc]
    show (c.p ≫ pullback.fst f c.q).base (ι.base w') = x
    rw [hιw]
    exact c.fst_apply
  · rw [Category.assoc]
    show (c.p ≫ pullback.snd f c.q).base (ι.base w') = c.b'
    rw [hιw]
    exact c.snd_apply
  · rw [Category.assoc]
    exact isVariety_comp_of_isOpenImmersion ι _ w'
  · rw [hsnd, c.c_snd, Category.assoc]
  · have h1 : ((ι ≫ c.p) ≫ pullback.fst f c.q).base ⁻¹' (DX.supp : Set X) =
        (ι ≫ c.c ≫ pullback.fst _ _).base ⁻¹'
          ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            c.σ).support : Set _) := by
      have h2 := c.preimage_supp
      rw [Category.assoc]
      exact (preimage_comp_base _ _ _).trans
        ((congrArg (Set.preimage ι.base) h2).trans (preimage_comp_base _ _ _).symm)
    refine h1.trans ((hpre _).trans ?_)
    exact congrArg _ hbdry
  · rw [hfst]
    exact hs'z

end MMP
