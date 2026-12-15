module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Morphisms.DerivationBaseChange
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.RingTheory.Derivation.Radical
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen

/-!
# The coordinate and weight derivations of a toroidal chart

Let `k` be a field of characteristic zero, `(B, D_B)` an SNC base over `k`, `f : W ⟶ B` a
morphism and `D_W ⊆ W` a reduced closed subscheme. Fix a toroidal chart `c`
(`ToroidalChartOverBase`) of `(W, D_W, f)`: it consists of a base chart `(V, u_1, …, u_r)` of
`(B, D_B)`, a toric monoid `Q` with a homomorphism `θ : ℕ^r → Q`, an integer `m ≥ 0`, a scheme
`U` and étale maps `φ : U ⟶ W` and `ψ : U ⟶ M`, where `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with
`𝔸^r = Spec k[ℕ^r]` mapped to by `V` through `u_1, …, u_r`, `𝔸_Q = Spec k[Q]` mapped to `𝔸^r`
through `θ`, and `𝔸^m = Spec k[z_1, …, z_m]`. Write `z_1, …, z_m` and `χ^q` (`q ∈ Q`) also for
the pullbacks to `U` along `ψ` of the coordinates of `𝔸^m` and of the monomials of `k[Q]`, and
`I_{D_W}` for the ideal sheaf of `D_W`.

For each `1 ≤ j ≤ m` there is a derivation `∂_j` of `𝒪_U` relative to `B`, and for each
homomorphism `ℓ : Qᵍᵖ / θᵍᵖ(ℤ^r) → k` a derivation `δ_ℓ` of `𝒪_U` relative to `B`, all of which map
the ideal `I_{D_W} 𝒪_U` of the scheme-theoretic preimage `φ⁻¹(D_W)` into itself, with
`∂_j(z_k) = δ_{jk}`, `∂_j(χ^q) = 0`, `δ_ℓ(χ^q) = ℓ(q) χ^q` and `δ_ℓ(z_k) = 0`.

They are obtained on `M` by base change of `∂/∂z_j` and of the weight derivation
`χ^q z^α ↦ ℓ(q) χ^q z^α`, and then extended along the étale map `ψ`.

## Main results

* `ToroidalChartOverBase.exists_coordDerivation_weightDerivation`: the derivations `∂_j` and `δ_ℓ`
  exist.

## Implementation notes

* Derivations of `𝒪_U` relative to `B` are
  `(PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c`; killing
  `(f ∘ φ)⁻¹ 𝒪_B` is built into this type. Such a derivation is `k`-linear, since the constants
  of `Γ(U, 𝒪_U)` are pulled back from `B` along `f ∘ φ` followed by the structure morphism
  `B ⟶ Spec k`.
* Mapping `I_{D_W} 𝒪_U` into itself is `IsLogDerivation (D_W.comap φ)`.
* A homomorphism `Qᵍᵖ → k` vanishing on `θᵍᵖ(ℤ^r)` is a homomorphism
  `Qᵍᵖ / θᵍᵖ(ℤ^r) → k`; its value at `q ∈ Q` is taken at the class of `q`.
* The scalar `ℓ(q) ∈ k` acts on `Γ(U, 𝒪_U)` through the structure morphism `U ⟶ Spec k`.
* Abramovich, Temkin and Włodarczyk work over `k = ℂ`; characteristic zero is used to see that
  the weight derivations preserve the radical ideal of the boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`,
  where `∂𝔸_Q` is the toric boundary of `𝔸_Q`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace ChartExistence

/-! ### Weight derivations of `k[Q][z]` -/

section Wt

variable {k B N : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommMonoid N]

/-- The linear map `∑ bₙ xⁿ ↦ ∑ (d bₙ + c n • bₙ) xⁿ` of `B[N]`. -/
private noncomputable def wtLin (d : Derivation k B B) (c : N →+ k) :
    AddMonoidAlgebra B N →ₗ[k] AddMonoidAlgebra B N :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    (Finsupp.lsum k fun n => (Finsupp.lsingle n).comp
      (d.toLinearMap + c n • LinearMap.id)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem wtLin_single (d : Derivation k B B) (c : N →+ k) (n : N) (b : B) :
    wtLin d c (AddMonoidAlgebra.single n b) = AddMonoidAlgebra.single n (d b + c n • b) := by
  simp only [wtLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeffLinearEquiv_symm_apply, Finsupp.lsum_single, LinearMap.coe_comp,
    LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply]
  rfl

private theorem wtLin_mul (d : Derivation k B B) (c : N →+ k) (f g : AddMonoidAlgebra B N) :
    wtLin d c (f * g) = f * wtLin d c g + g * wtLin d c f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add]; ring
  | single a x =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add]; ring
    | single b y =>
      rw [AddMonoidAlgebra.single_mul_single, wtLin_single, wtLin_single, wtLin_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm b a,
        ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [Derivation.leibniz, smul_eq_mul, map_add, add_smul, smul_eq_mul]
      simp only [mul_add, mul_smul_comm, mul_comm y x]
      abel

/-- The weight derivation attached to a derivation `d` of `B` and an additive map `c : N →+ k`
on the monoid algebra `B[N]`. -/
private noncomputable def wtDer (d : Derivation k B B) (c : N →+ k) :
    Derivation k (AddMonoidAlgebra B N) (AddMonoidAlgebra B N) where
  toLinearMap := wtLin d c
  map_one_eq_zero' := by
    have := wtLin_single d c 0 1
    simpa [map_zero, ← AddMonoidAlgebra.one_def] using this
  leibniz' f g := by
    simpa only [smul_eq_mul] using wtLin_mul d c f g

private theorem wtDer_single (d : Derivation k B B) (c : N →+ k) (n : N) (b : B) :
    wtDer d c (AddMonoidAlgebra.single n b) = AddMonoidAlgebra.single n (d b + c n • b) :=
  wtLin_single d c n b

end Wt

section Weight

variable {k Q σ : Type*} [Field k] [AddCommMonoid Q]

/-- The weight derivation `χ^q ↦ ℓ(q) χ^q` of `k[Q]`. -/
private noncomputable def wQ (ℓ : Q →+ k) :
    Derivation k (AddMonoidAlgebra k Q) (AddMonoidAlgebra k Q) :=
  wtDer (0 : Derivation k k k) ℓ

private theorem wQ_single (ℓ : Q →+ k) (q : Q) (c : k) :
    wQ ℓ (AddMonoidAlgebra.single q c) = AddMonoidAlgebra.single q (ℓ q • c) := by
  simp [wQ, wtDer_single]

private theorem wQ_of' (ℓ : Q →+ k) (q : Q) :
    wQ ℓ (AddMonoidAlgebra.of' k Q q) = ℓ q • AddMonoidAlgebra.of' k Q q := by
  unfold AddMonoidAlgebra.of'
  rw [wQ_single]
  simp

/-- The weight derivation `χ^q x^α ↦ ℓ(q) χ^q x^α` of `k[Q][x_i]`. -/
private noncomputable def wP (σ : Type*) (ℓ : Q →+ k) :
    Derivation k (MvPolynomial σ (AddMonoidAlgebra k Q))
      (MvPolynomial σ (AddMonoidAlgebra k Q)) :=
  wtDer (wQ ℓ) (0 : (σ →₀ ℕ) →+ k)

private theorem wP_C (ℓ : Q →+ k) (x : AddMonoidAlgebra k Q) :
    wP σ ℓ (MvPolynomial.C x) = MvPolynomial.C (wQ ℓ x) := by
  show wtDer _ (0 : (σ →₀ ℕ) →+ k) (AddMonoidAlgebra.single 0 x) = AddMonoidAlgebra.single 0 _
  rw [wtDer_single]
  simp

private theorem wP_X (ℓ : Q →+ k) (j : σ) : wP σ ℓ (MvPolynomial.X j) = 0 := by
  show wtDer _ (0 : (σ →₀ ℕ) →+ k) (AddMonoidAlgebra.single (Finsupp.single j 1) 1) = 0
  rw [wtDer_single]
  have : wQ ℓ (1 : AddMonoidAlgebra k Q) = 0 := Derivation.map_one_eq_zero _
  rw [this]
  simp

private theorem wP_C_of' (ℓ : Q →+ k) (q : Q) :
    wP σ ℓ (MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) =
      ℓ q • MvPolynomial.C (AddMonoidAlgebra.of' k Q q) := by
  classical
  rw [wP_C, wQ_of']
  ext1 s
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_smul, MvPolynomial.coeff_C]
  split_ifs <;> simp

private theorem wQ_mapDomain {N : Type*} [AddCommMonoid N] (θ : N →+ Q) (ℓ : Q →+ k)
    (hℓ : ∀ n, ℓ (θ n) = 0) (a : AddMonoidAlgebra k N) :
    wQ ℓ (AddMonoidAlgebra.mapDomainRingHom k θ a) = 0 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single n c =>
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, wQ_single,
      hℓ, zero_smul]
    simp

private theorem wP_algebraMap {N : Type*} [AddCommMonoid N] (θ : N →+ Q) (ℓ : Q →+ k)
    (hℓ : ∀ n, ℓ (θ n) = 0) (a : AddMonoidAlgebra k N) :
    wP σ ℓ (MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a)) = 0 := by
  rw [wP_C, wQ_mapDomain θ ℓ hℓ, map_zero]

/-- An additive Leibniz map killing the image of `A` is an `A`-derivation. -/
private theorem exists_derivation_of_leibniz {A P : Type*} [CommRing A] [CommRing P] [Algebra A P]
    (D : P →+ P) (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hker : ∀ a, D (algebraMap A P a) = 0) :
    ∃ d : Derivation A P P, ∀ x, d x = D x := by
  refine ⟨Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a x => by
        rw [Algebra.smul_def, hmul, hker, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
    (fun x y => by
      show D (x * y) = x • D y + y • D x
      rw [hmul, smul_eq_mul, smul_eq_mul]), fun x => rfl⟩

section Derivs

variable {N : Type*} [AddCommMonoid N] (θ : N →+ Q)
  [Algebra (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))]
  (hA : ∀ a : AddMonoidAlgebra k N,
    algebraMap (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) a =
      MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a))

include hA in
/-- The coordinate derivations `∂/∂z_j` of `k[Q][z]`, as derivations over `k[N]`. -/
private theorem exists_pderiv [DecidableEq σ] (j : σ) :
    ∃ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
        (MvPolynomial σ (AddMonoidAlgebra k Q)),
      (∀ l, d (MvPolynomial.X l) = if j = l then 1 else 0) ∧
      (∀ x, d (MvPolynomial.C x) = 0) ∧
      (∀ x, d x = MvPolynomial.pderiv j x) := by
  obtain ⟨d, hd⟩ := exists_derivation_of_leibniz (A := AddMonoidAlgebra k N)
    (MvPolynomial.pderiv (R := AddMonoidAlgebra k Q) j).toLinearMap.toAddMonoidHom
    (fun x y => by
      have := (MvPolynomial.pderiv (R := AddMonoidAlgebra k Q) j).leibniz x y
      simpa [smul_eq_mul, mul_comm] using this)
    (fun a => by
      rw [hA]
      simp)
  refine ⟨d, fun l => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hd]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  · rw [hd]; simp
  · rw [hd]; rfl

include hA in
/-- The weight derivations `χ^q z^α ↦ ℓ(q) χ^q z^α` as derivations over `k[N]`. -/
private theorem exists_weight (ℓ : Q →+ k) (hℓ : ∀ n, ℓ (θ n) = 0) :
    ∃ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
        (MvPolynomial σ (AddMonoidAlgebra k Q)),
      (∀ l, d (MvPolynomial.X l) = 0) ∧
      (∀ q, d (MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) =
        ℓ q • MvPolynomial.C (AddMonoidAlgebra.of' k Q q)) ∧
      (∀ x, d (MvPolynomial.C x) = MvPolynomial.C (wQ ℓ x)) ∧
      (∀ x, d x = wP σ ℓ x) := by
  classical
  obtain ⟨d, hd⟩ := exists_derivation_of_leibniz (A := AddMonoidAlgebra k N)
    (wP σ ℓ).toLinearMap.toAddMonoidHom
    (fun x y => by
      have := (wP σ ℓ).leibniz x y
      simpa [smul_eq_mul, mul_comm] using this)
    (fun a => by
      rw [hA]
      exact wP_algebraMap θ ℓ hℓ a)
  refine ⟨d, fun l => ?_, fun q => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hd]; exact wP_X ℓ l
  · rw [hd]; exact wP_C_of' ℓ q
  · rw [hd]; exact wP_C ℓ x
  · rw [hd]; rfl

end Derivs

end Weight

/-! ### Preservation of the ideal of the toric boundary -/

/-- A derivation compatible with an additive endomorphism `dX` of the global sections of an affine
scheme `X` along `π : Y ⟶ X` preserves the pulled back ideal sheaf `I.comap π` as soon as `dX`
preserves `I(X)`. -/
private theorem d_mem_ideal_comap_affine {Y X S : Scheme.{u}} [IsAffine X] (π : Y ⟶ X)
    (I : X.IdealSheafData) (dX : Γ(X, ⊤) →+ Γ(X, ⊤))
    (hdX : ∀ a ∈ I.ideal ⟨⊤, isAffineOpen_top X⟩, dX a ∈ I.ideal ⟨⊤, isAffineOpen_top X⟩)
    {g : Y ⟶ S} (δ : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation g.c)
    (hδ : ∀ a : Γ(X, ⊤), δ.d (X := op ⊤) (π.appTop a) = π.appTop (dX a)) :
    ∀ (W : Y.affineOpens), ∀ s ∈ (I.comap π).ideal W,
      δ.d (X := op W.1) s ∈ (I.comap π).ideal W := by
  intro W s hs
  obtain ⟨D, hD⟩ : ∃ D : Γ(Y, W.1) →+ Γ(Y, W.1), ∀ x, D x = δ.d (X := op W.1) x :=
    ⟨δ.d, fun _ => rfl⟩
  set J := I.comap π with hJ
  have hloc : ∀ (x : Y) (hx : x ∈ W.1), Y.presheaf.germ W.1 x hx (D s) ∈
      Ideal.map (Y.presheaf.germ W.1 x hx).hom (J.ideal W) := by
    intro x hx
    obtain ⟨W', hW', hxW', hsub⟩ := exists_isAffineOpen_mem_and_subset (x := x)
      (U := W.1) hx
    have hle : W' ≤ W.1 := hsub
    have hleV : W' ≤ π ⁻¹ᵁ (⊤ : X.Opens) := fun y _ => trivial
    have hres : (Y.presheaf.map (homOfLE hle).op).hom s ∈ J.ideal ⟨W', hW'⟩ := by
      rw [← J.map_ideal (U := ⟨W', hW'⟩) (V := W) hle]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨D', hD'⟩ : ∃ D' : Γ(Y, W') →+ Γ(Y, W'), ∀ x, D' x = δ.d (X := op W') x :=
      ⟨δ.d, fun _ => rfl⟩
    have hmul : ∀ a b : Γ(Y, W'), D' (a * b) = a * D' b + b * D' a := fun a b => by
      rw [hD', hD', hD']; exact δ.d_mul (X := op W') a b
    have key : ∀ a : Γ(X, ⊤), D' (π.appLE ⊤ W' hleV a) = π.appLE ⊤ W' hleV (dX a) := by
      intro a
      rw [hD']
      have h1 : δ.d (X := op (π ⁻¹ᵁ ⊤)) (π.app ⊤ a) = π.app ⊤ (dX a) := hδ a
      have := δ.d_map (homOfLE hleV).op (π.app ⊤ a)
      rw [h1] at this
      exact this
    have claim : ∀ t ∈ J.ideal ⟨W', hW'⟩, D' t ∈ J.ideal ⟨W', hW'⟩ := by
      intro t ht
      rw [Stacks.IdealSheaf.ideal_comap_appLE I π ⟨⊤, isAffineOpen_top X⟩ ⟨W', hW'⟩ hleV] at ht ⊢
      induction ht using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        rw [key]
        exact Ideal.mem_map_of_mem _ (hdX a ha)
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul c x hxm hx =>
        change D' (c * x) ∈ _
        rw [hmul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hx) (Ideal.mul_mem_right _ _ hxm)
    have hA := claim _ hres
    rw [hD'] at hA
    have hdm := δ.d_map (homOfLE hle).op s
    have e : δ.d (X := op W') ((Y.presheaf.map (homOfLE hle).op).hom s) =
        (Y.presheaf.map (homOfLE hle).op).hom (D s) := by
      rw [hdm, hD]; rfl
    rw [e] at hA
    have h2 := Ideal.mem_map_of_mem (Y.presheaf.germ W' x hxW').hom hA
    rw [← J.map_ideal (U := ⟨W', hW'⟩) (V := W) hle, Ideal.map_map] at h2
    have e2 : (Y.presheaf.germ W' x hxW').hom.comp (Y.presheaf.map (homOfLE hle).op).hom =
        (Y.presheaf.germ W.1 x hx).hom :=
      RingHom.ext fun y => Y.presheaf.germ_res_apply (homOfLE hle) x hxW' y
    have e3 : (Y.presheaf.germ W.1 x hx).hom (D s) =
        (Y.presheaf.germ W' x hxW').hom ((Y.presheaf.map (homOfLE hle).op).hom (D s)) :=
      (Y.presheaf.germ_res_apply (homOfLE hle) x hxW' (D s)).symm
    rw [e3, ← e2]
    exact h2
  have heq : J.ideal W = J.ideal W ⊔ Ideal.span {D s} := by
    rw [W.2.ideal_ext_iff]
    intro x hx
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    exact (sup_eq_left.2 (Ideal.span_le.2 (by simpa using hloc x hx))).symm
  have H : D s ∈ J.ideal W := by
    rw [heq]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  exact (hD s) ▸ H

private theorem vanishing_top {R : Type u} [CommRing R]
    (Z : TopologicalSpace.Closeds (Spec (CommRingCat.of R))) (x₀ : R)
    (hZ : (Z : Set (Spec (CommRingCat.of R))) = (PrimeSpectrum.zeroLocus {x₀} :
      Set (PrimeSpectrum R))) (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a ∈
      (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        a ∈ (Ideal.span {x₀}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec, PrimeSpectrum.mem_vanishingIdeal]
  have hrad : (Ideal.span {x₀}).radical =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus {x₀}) := by
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  rw [hrad, PrimeSpectrum.mem_vanishingIdeal]
  set e := Scheme.ΓSpecIso (CommRingCat.of R) with he
  have hinv : ∀ x : PrimeSpectrum Γ(Spec (CommRingCat.of R), ⊤),
      (Scheme.Spec.mapIso e.op).inv x = PrimeSpectrum.comap e.inv.hom x := fun x => rfl
  have hid : ∀ p : PrimeSpectrum R,
      PrimeSpectrum.comap e.inv.hom (PrimeSpectrum.comap e.hom.hom p) = p := by
    intro p
    ext r
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  refine ⟨fun H p hp => ?_, fun H x hx => ?_⟩
  · have := H (PrimeSpectrum.comap e.hom.hom p) (by
      show (Scheme.Spec.mapIso e.op).inv (PrimeSpectrum.comap e.hom.hom p) ∈
        (Z : Set (Spec (CommRingCat.of R)))
      rw [hinv, hid, hZ]
      exact hp)
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this
  · have hx' : PrimeSpectrum.comap e.inv.hom x ∈ PrimeSpectrum.zeroLocus {x₀} := by
      have : (Scheme.Spec.mapIso e.op).inv x ∈ (Z : Set (Spec (CommRingCat.of R))) := hx
      rw [hinv, hZ] at this
      exact this
    have := H _ hx'
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this

/-- The ideal of the toric boundary is the radical of a principal monomial ideal. -/
private theorem exists_boundary_mem_iff_mem_radical (k : Type u) [CommRing k] (Q : Type u) [AddCommMonoid Q]
    [AddMonoid.FG Q] :
    ∃ q₀ : Q, ∀ a : AddMonoidAlgebra k Q,
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom a ∈
        (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        a ∈ (Ideal.span {AddMonoidAlgebra.of' k Q q₀}).radical := by
  obtain ⟨S, hS, hfin⟩ := AddMonoid.fg_iff.1 (inferInstance : AddMonoid.FG Q)
  haveI : Fintype S := hfin.fintype
  have hg : AddSubmonoid.closure (Set.range (fun i : S => (i : Q))) = ⊤ := by
    have : Set.range (fun i : S => (i : Q)) = S := by
      ext x; simp
    rw [this]
    exact hS
  obtain ⟨-, hq⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (fun i : S => (i : Q)) hg
  refine ⟨∑ i : S, (i : Q), fun a => ?_⟩
  have hZ : ((⟨closure (Set.range (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ,
      isClosed_closure⟩ : TopologicalSpace.Closeds (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))) :
        Set (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))) =
      (PrimeSpectrum.zeroLocus {AddMonoidAlgebra.of' k Q (∑ i : S, (i : Q))} :
        Set (PrimeSpectrum (AddMonoidAlgebra k Q))) := by
    show closure ((Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ) = _
    rw [hq, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    exact (congrArg closure (compl_compl (PrimeSpectrum.zeroLocus
      {AddMonoidAlgebra.of' k Q (∑ i : S, (i : Q))}))).trans
      (PrimeSpectrum.isClosed_zeroLocus _).closure_eq
  unfold monoidToricBoundary
  exact vanishing_top _ _ hZ a

/-- The weight derivations preserve the ideal of the toric boundary. -/
private theorem weight_mem_boundary (k : Type u) [Field k] [CharZero k] (Q : Type u)
    [AddCommMonoid Q] [AddMonoid.FG Q]
    (d : Derivation k (AddMonoidAlgebra k Q) (AddMonoidAlgebra k Q))
    (hd : ∀ q, ∃ c : k, d (AddMonoidAlgebra.of' k Q q) = c • AddMonoidAlgebra.of' k Q q)
    (a : Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤))
    (ha : a ∈ (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩) :
    (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom
      (d ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).hom.hom a)) ∈
        (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  obtain ⟨q₀, hq₀⟩ := exists_boundary_mem_iff_mem_radical k Q
  rw [hq₀]
  have ha' : (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).inv.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k Q))).hom.hom a) ∈
        (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ := by simpa using ha
  rw [hq₀] at ha'
  refine MMP.Derivation.map_mem_radical d _ ?_ ha'
  intro x hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨c, hc⟩ := hd q₀
  rw [_root_.Derivation.leibniz, hc]
  refine Ideal.add_mem _ (Ideal.mem_span_singleton'.2 ⟨c • b, ?_⟩)
    (Ideal.mem_span_singleton'.2 ⟨d b, ?_⟩)
  · rw [smul_mul_assoc, smul_eq_mul, mul_smul_comm]
  · rw [smul_eq_mul, mul_comm]

/-! ### The model: `𝔸(σ; V ×_{Spec A} Spec K)` is `V ×_{Spec A} Spec K[σ]` -/

/-- Sections of the morphism `X.toSpecΓ ≫ Spec.map f`. -/
private theorem toSpecΓ_map_appTop {X : Scheme.{u}} {P : Type u} [CommRing P]
    (f : P →+* Γ(X, ⊤)) (p : P) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of P)).inv p) =
      f p := by
  rw [Scheme.Hom.comp_appTop]
  simp

private theorem specMap_appTop_inv {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (a : A) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of B)).inv (f a) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  exact (congrArg (fun φ => φ.hom a) this).symm

private theorem toSpecΓ_comp_map' {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
  have h := Scheme.toSpecΓ_naturality g
  rw [Spec.map_comp, ← Category.assoc, ← h, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

section Iso

variable {R K : Type u} [CommRing R] [CommRing K] (α : R →+* K) (σ : Type u)
  {S : Scheme.{u}} (g : S ⟶ Spec (.of R))

/-- The ring map `R → K[σ]` of the algebra structure used for the model. -/
private noncomputable abbrev rhoMap : R →+* MvPolynomial σ K :=
  (MvPolynomial.C : K →+* MvPolynomial σ K).comp α

private theorem exists_iso_affineSpace_pullback :
    ∃ e : 𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ≅
        pullback g (Spec.map (CommRingCat.ofHom (rhoMap α σ))),
      e.hom ≫ pullback.fst g (Spec.map (CommRingCat.ofHom (rhoMap α σ))) =
        (𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ↘ _) ≫
          pullback.fst g (Spec.map (CommRingCat.ofHom α)) ∧
      (∀ x : K, (e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (rhoMap α σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv (MvPolynomial.C x)) =
        ((𝔸(σ; pullback g (Spec.map (CommRingCat.ofHom α))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop
          ((Scheme.ΓSpecIso (.of K)).inv x)) ∧
      (∀ j, (e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (rhoMap α σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ K))).inv (MvPolynomial.X j)) =
        AffineSpace.coord _ j) := by
  set X0 := pullback g (Spec.map (CommRingCat.ofHom α)) with hX0
  set P := MvPolynomial σ K with hP
  let ρ : R →+* P := (MvPolynomial.C : K →+* P).comp α
  let T : Spec (.of P) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* P))
  have hρ : Spec.map (CommRingCat.ofHom ρ) = T ≫ Spec.map (CommRingCat.ofHom α) := by
    rw [← Spec.map_comp]; rfl
  let π : 𝔸(σ; X0) ⟶ X0 := 𝔸(σ; X0) ↘ X0
  let Y := pullback g (Spec.map (CommRingCat.ofHom ρ))
  -- the map `Y ⟶ X0`
  let y0 : Y ⟶ X0 := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ T) (by
    rw [Category.assoc, ← hρ]; exact pullback.condition)
  let v : σ → Γ(Y, ⊤) := fun j =>
    (pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
      ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.X j))
  let e' : Y ⟶ 𝔸(σ; X0) := AffineSpace.homOfVector y0 v
  -- the ring map `P → Γ(𝔸(σ; X0), ⊤)`
  let r : K →+* Γ(𝔸(σ; X0), ⊤) :=
    ((π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop.hom).comp
      (Scheme.ΓSpecIso (.of K)).inv.hom
  let hom : P →+* Γ(𝔸(σ; X0), ⊤) := MvPolynomial.eval₂Hom r (fun j => AffineSpace.coord X0 j)
  let σ' : 𝔸(σ; X0) ⟶ Spec (.of P) :=
    (𝔸(σ; X0)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom hom)
  have hσ'app : ∀ p : P, σ'.appTop ((Scheme.ΓSpecIso (.of P)).inv p) = hom p :=
    fun p => toSpecΓ_map_appTop hom p
  have hom_C : ∀ x : K, hom (MvPolynomial.C x) = r x := fun x => MvPolynomial.eval₂_C _ _ x
  have hom_X : ∀ j, hom (MvPolynomial.X j) = AffineSpace.coord X0 j :=
    fun j => MvPolynomial.eval₂_X _ _ j
  have hσ'T : σ' ≫ T = π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α)) := by
    have h1 : CommRingCat.ofHom (MvPolynomial.C : K →+* P) ≫ CommRingCat.ofHom hom =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop := by
      ext x
      exact hom_C x
    show (𝔸(σ; X0)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* P)) = _
    rw [← Spec.map_comp, h1, toSpecΓ_comp_map']
  have hσ'ρ : σ' ≫ Spec.map (CommRingCat.ofHom ρ) =
      (π ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α))) ≫ g := by
    rw [hρ, ← Category.assoc, hσ'T, Category.assoc, Category.assoc, ← pullback.condition]
  let e : 𝔸(σ; X0) ⟶ Y := pullback.lift (π ≫ pullback.fst _ _) σ' hσ'ρ.symm
  have he_fst : e ≫ pullback.fst g (Spec.map (CommRingCat.ofHom ρ)) =
      π ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α)) := pullback.lift_fst _ _ _
  have he_snd : e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ)) = σ' :=
    pullback.lift_snd _ _ _
  have hy0_fst : y0 ≫ pullback.fst g (Spec.map (CommRingCat.ofHom α)) =
      pullback.fst g (Spec.map (CommRingCat.ofHom ρ)) := pullback.lift_fst _ _ _
  have hy0_snd : y0 ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α)) =
      pullback.snd g (Spec.map (CommRingCat.ofHom ρ)) ≫ T := pullback.lift_snd _ _ _
  have hey : e ≫ y0 = π := by
    apply pullback.hom_ext
    · rw [Category.assoc, hy0_fst, he_fst]
    · rw [Category.assoc, hy0_snd, ← Category.assoc, he_snd, hσ'T]
  have hee' : e ≫ e' = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, hey, Category.id_comp]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      show e.appTop (e'.appTop (AffineSpace.coord X0 j)) = _
      rw [AffineSpace.homOfVector_appTop_coord]
      show e.appTop ((pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
        ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.X j))) = _
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he_snd, hσ'app, hom_X]
      simp
  have he'e : e' ≫ e = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, he_fst, ← Category.assoc, AffineSpace.homOfVector_over, hy0_fst,
        Category.id_comp]
    · rw [Category.assoc, he_snd, Category.id_comp]
      apply ext_of_isAffine
      rw [← cancel_epi (Scheme.ΓSpecIso (.of P)).inv]
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro x
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, hσ'app, hom_C]
        show e'.appTop ((π ≫ pullback.snd g (Spec.map (CommRingCat.ofHom α))).appTop
          ((Scheme.ΓSpecIso (.of K)).inv x)) = _
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Category.assoc,
          AffineSpace.homOfVector_over, hy0_snd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        show _ = (pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop
          ((Scheme.ΓSpecIso (.of P)).inv (MvPolynomial.C x))
        rw [← specMap_appTop_inv (MvPolynomial.C : K →+* P) x]
      · intro j
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, hσ'app, hom_X]
        exact AffineSpace.homOfVector_appTop_coord _ _ _
  refine ⟨⟨e, e', hee', he'e⟩, he_fst, ?_, ?_⟩
  · intro x
    show (e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop _ = _
    rw [he_snd, hσ'app, hom_C]
    rfl
  · intro j
    show (e ≫ pullback.snd g (Spec.map (CommRingCat.ofHom ρ))).appTop _ = _
    rw [he_snd, hσ'app, hom_X]

end Iso

/-- A derivation relative to `p` is a derivation relative to `p ≫ ι`, with the same values. -/
private theorem exists_derivation_comp {U S T : Scheme.{u}} (p : U ⟶ S) (ι : S ⟶ T) (f' : U ⟶ T)
    (h : p ≫ ι = f') (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation p.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      ∀ (W : U.Opens) (a : Γ(U, W)), D'.d (X := op W) a = D.d (X := op W) a := by
  subst h
  exact ⟨PresheafOfModulesOfCommRing.Derivation.mk D.d D.d_mul D.d_map
    (fun {X} a => D.d_app (X := op (ι ⁻¹ᵁ X.unop)) (ι.app X.unop a)), fun _ _ => rfl⟩

section Gen

variable {k : Type u} [Field k] [CharZero k] {Q : Type u} [AddCommMonoid Q] [AddMonoid.FG Q]
  {N : Type u} [AddCommMonoid N] (θ : N →+ Q) {σ : Type u} [DecidableEq σ]

/-- A derivation compatible with an additive map `wq` of `k[Q]` along `π : U ⟶ 𝔸_Q` is
logarithmic along the pullback of the toric boundary as soon as `wq` preserves its ideal. -/
private theorem isLogDerivation_boundary {U S : Scheme.{u}} {g : U ⟶ S}
    (π : U ⟶ Spec (.of (AddMonoidAlgebra k Q)))
    (wq : AddMonoidAlgebra k Q →+ AddMonoidAlgebra k Q)
    (hwq : ∀ a ∈ (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩,
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
        (wq ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).hom.hom a)) ∈
        (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)
    (δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (hδ : ∀ x : AddMonoidAlgebra k Q,
      δ.d (X := op ⊤) (π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x)) =
        π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (wq x))) :
    IsLogDerivation ((monoidToricBoundary k Q).comap π) δ := by
  intro W a ha
  refine d_mem_ideal_comap_affine π (monoidToricBoundary k Q)
    (AddMonoidHom.mk' (fun a => (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
      (wq ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).hom.hom a))) (by intros; simp))
    hwq δ ?_ W a ha
  intro a
  have := hδ ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).hom.hom a)
  simpa using this

private theorem exists_derivations_of_etale {S T U : Scheme.{u}}
    (g : S ⟶ Spec (.of (AddMonoidAlgebra k N))) (ι : S ⟶ T) (t : T ⟶ Spec (.of k))
    (hgt : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))) = ι ≫ t)
    (ψ : U ⟶ 𝔸(σ; pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (hψ : Etale ψ) (f' : U ⟶ T)
    (hf' : ψ ≫ (𝔸(σ; pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
      pullback.fst g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫
        ι = f') :
    ∃ (dz : σ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c)
      (dℓ : (ℓ : Q →+ k) → (∀ n, ℓ (θ n) = 0) →
        (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c),
      (∀ j, IsLogDerivation ((monoidToricBoundary k Q).comap
        (ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
        (dz j)) ∧
      (∀ ℓ hℓ, IsLogDerivation ((monoidToricBoundary k Q).comap
        (ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
        (dℓ ℓ hℓ)) ∧
      (∀ j l, (dz j).d (X := op ⊤) (ψ.appTop (AffineSpace.coord _ l)) =
        if j = l then (1 : Γ(U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤)
        ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q))) = 0) ∧
      (∀ ℓ hℓ q, (dℓ ℓ hℓ).d (X := op ⊤)
        ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q))) =
        (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv (ℓ q)) *
          ((ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q)))) ∧
      (∀ ℓ hℓ j, (dℓ ℓ hℓ).d (X := op ⊤) (ψ.appTop (AffineSpace.coord _ j)) = 0) := by
  obtain ⟨e, he_fst, he_C, he_X⟩ :=
    exists_iso_affineSpace_pullback (AddMonoidAlgebra.mapDomainRingHom k θ) σ g
  letI inst : Algebra (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) :=
    (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ).toAlgebra
  have hA : ∀ a : AddMonoidAlgebra k N,
      algebraMap (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q)) a =
        MvPolynomial.C (AddMonoidAlgebra.mapDomainRingHom k θ a) := fun a => rfl
  -- the ring map `K[σ] → Γ(U, ⊤)` given by `ψ ≫ e`
  let Eh : MvPolynomial σ (AddMonoidAlgebra k Q) →+* Γ(U, ⊤) :=
    (ψ.appTop.hom).comp (((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop.hom).comp
        (Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv.hom)
  have hz : ∀ l, ψ.appTop (AffineSpace.coord _ l) = Eh (MvPolynomial.X l) := fun l => by
    show _ = ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop _)
    rw [he_X]
  have hχ : ∀ x : AddMonoidAlgebra k Q,
      (ψ ≫ (𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x) =
        Eh (MvPolynomial.C x) := fun x => by
    show ψ.appTop (((𝔸(σ; pullback g
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd g (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
          ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x)) =
      ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
      (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop _)
    rw [he_C]
  haveI : Etale (ψ ≫ e.hom) := inferInstance
  have ext : ∀ d : Derivation (AddMonoidAlgebra k N) (MvPolynomial σ (AddMonoidAlgebra k Q))
      (MvPolynomial σ (AddMonoidAlgebra k Q)),
      ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
        ∀ x, δ.d (X := op ⊤) (Eh x) = Eh (d x) := by
    intro d
    obtain ⟨D, hD⟩ := exists_derivation_pullback_snd_appTop d g
    obtain ⟨δU, hδU, -⟩ := MMP.Etale.existsUnique_derivation_extension (ψ ≫ e.hom)
      (pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))) D
    obtain ⟨δ, hδ⟩ := exists_derivation_comp
      ((ψ ≫ e.hom) ≫ pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))) ι f' (by
      rw [Category.assoc, Category.assoc, ← Category.assoc e.hom, he_fst]
      simpa using hf') δU
    refine ⟨δ, fun x => ?_⟩
    have h2 : D.d (X := op ⊤) ((pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv x)) =
        (pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv (d x)) := hD x
    have h1 := hδU ⊤ ((pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
          ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv x))
    rw [h2] at h1
    rw [hδ ⊤ (Eh x)]
    exact h1
  have hconst : ∀ c : k, Eh (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c) =
      (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    intro c
    have hk : algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) =
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ).comp
          (algebraMap k (AddMonoidAlgebra k N)) := by
      ext c
      simp [MvPolynomial.algebraMap_apply]
    have hk' : Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)))) =
        Spec.map (CommRingCat.ofHom (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))) := by
      rw [← Spec.map_comp, hk]
      rfl
    have hfι : ψ ≫ e.hom ≫ pullback.fst g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ))) ≫ ι = f' := by
      rw [← Category.assoc e.hom, he_fst]
      simpa using hf'
    have hmor : ψ ≫ e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)))) = f' ≫ t := by
      rw [hk', ← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc, hgt]
      rw [← hfι]
      simp
    have h1 : (Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv
        (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c) =
        (Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q))))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c) := (specMap_appTop_inv _ c).symm
    show ψ.appTop ((e.hom ≫ pullback.snd g (Spec.map (CommRingCat.ofHom
        (rhoMap (AddMonoidAlgebra.mapDomainRingHom k θ) σ)))).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial σ (AddMonoidAlgebra k Q)))).inv
          (algebraMap k (MvPolynomial σ (AddMonoidAlgebra k Q)) c))) = _
    rw [h1, ← hmor]
    rfl
  have Hz : ∀ j : σ, ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      (∀ l, δ.d (X := op ⊤) (Eh (MvPolynomial.X l)) = if j = l then (1 : Γ(U, ⊤)) else 0) ∧
      (∀ x, δ.d (X := op ⊤) (Eh (MvPolynomial.C x)) = 0) := by
    intro j
    obtain ⟨d, hdX, hdC, -⟩ := exists_pderiv θ hA j
    obtain ⟨δ, hδ⟩ := ext d
    refine ⟨δ, fun l => ?_, fun x => ?_⟩
    · rw [hδ, hdX]
      split_ifs
      · exact map_one Eh
      · exact map_zero Eh
    · rw [hδ, hdC]
      exact map_zero Eh
  have Hw : ∀ ℓ : Q →+ k, (∀ n, ℓ (θ n) = 0) →
      ∃ δ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f'.c,
      (∀ j, δ.d (X := op ⊤) (Eh (MvPolynomial.X j)) = 0) ∧
      (∀ x, δ.d (X := op ⊤) (Eh (MvPolynomial.C x)) = Eh (MvPolynomial.C (wQ ℓ x))) ∧
      (∀ q, δ.d (X := op ⊤) (Eh (MvPolynomial.C (AddMonoidAlgebra.of' k Q q))) =
        (f' ≫ t).appTop ((Scheme.ΓSpecIso (.of k)).inv (ℓ q)) *
          Eh (MvPolynomial.C (AddMonoidAlgebra.of' k Q q))) := by
    intro ℓ hℓ
    obtain ⟨d, hdX, hdq, hdC, -⟩ := exists_weight θ hA ℓ hℓ
    obtain ⟨δ, hδ⟩ := ext d
    refine ⟨δ, fun j => ?_, fun x => ?_, fun q => ?_⟩
    · rw [hδ, hdX]
      exact map_zero Eh
    · rw [hδ, hdC]
    · rw [hδ, hdq, Algebra.smul_def, map_mul, hconst]
  choose dz hdz using Hz
  choose dℓ hdℓ using Hw
  refine ⟨dz, dℓ, fun j => ?_, fun ℓ hℓ => ?_, fun j l => ?_, fun j q => ?_, fun ℓ hℓ q => ?_,
    fun ℓ hℓ j => ?_⟩
  · refine isLogDerivation_boundary _ 0 (fun a _ => by simp [Ideal.zero_mem]) (dz j) fun x => ?_
    rw [hχ, (hdz j).2 x]
    change (0 : Γ(U, ⊤)) = _
    simp
  · refine isLogDerivation_boundary _ (wQ ℓ).toLinearMap.toAddMonoidHom
      (fun a ha => weight_mem_boundary k Q (wQ ℓ) (fun q => ⟨ℓ q, wQ_of' ℓ q⟩) a ha)
      (dℓ ℓ hℓ) fun x => ?_
    rw [hχ, (hdℓ ℓ hℓ).2.1, hχ]
    rfl
  · rw [hz, (hdz j).1]
  · rw [hχ, (hdz j).2]
  · rw [hχ, (hdℓ ℓ hℓ).2.2]
  · rw [hz, (hdℓ ℓ hℓ).1]

end Gen

private theorem uV_comp {k : Type u} [Field k] {r : ℕ} {Vs : Scheme.{u}}
    (g : Vs ⟶ Spec (CommRingCat.of k)) (vals : ULift.{u} (Fin r) → Γ(Vs, ⊤)) :
    (Vs.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom vals) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(Vs, ⊤))) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = g := by
  rw [Category.assoc, ← Spec.map_comp]
  have : CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ≫
      (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom vals) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(Vs, ⊤)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop := by
    ext a
    simp
  rw [this]
  exact toSpecΓ_comp_map' g

end ChartExistence

/-- **The chart derivations exist.** For a toroidal chart `c` over a field `k` of characteristic
zero, there are derivations `∂_j` (`j < m`) of `𝒪_U` relative to `B` with `∂_j(z_l) = δ_{jl}` and
`∂_j(χ^q) = 0`, and for every homomorphism `ℓ : Qᵍᵖ / θᵍᵖ(ℤ^r) → k` a derivation `δ_ℓ` of `𝒪_U`
relative to `B` with `δ_ℓ(χ^q) = ℓ(q) χ^q` and `δ_ℓ(z_j) = 0`, all of which are logarithmic along
the scheme-theoretic preimage `φ⁻¹(D_W)`. -/
@[mmp "lem_tzn1_log_derivations_chart_existence"]
public theorem ToroidalChartOverBase.exists_coordDerivation_weightDerivation {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : k → Γ(c.U, ⊤) := fun a ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    let G := Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
    let ev : (G →+ k) → c.Q → k := fun ℓ q ↦
      ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))
    ∃ (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
      (dℓ : (G →+ k) → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j, IsLogDerivation (DW.comap c.φ) (dz j)) ∧
      (∀ ℓ, IsLogDerivation (DW.comap c.φ) (dℓ ℓ)) ∧
      (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) ∧
      (∀ ℓ q, (dℓ ℓ).d (X := op ⊤) (χ q) = const (ev ℓ q) * χ q) ∧
      (∀ ℓ j, (dℓ ℓ).d (X := op ⊤) (z j) = 0) := by
  intro χ z const G ev
  haveI := c.etale_ψ
  have hgt := ChartExistence.uV_comp (c.V.ι ≫ sB)
    (fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))
  let ℓ' : (G →+ k) → (c.Q →+ k) := fun ℓ =>
    ℓ.comp ((QuotientAddGroup.mk' _).comp Algebra.GrothendieckAddGroup.of)
  have hℓ' : ∀ (ℓ : G →+ k) (n : ULift.{u} (Fin c.r) →₀ ℕ), ℓ' ℓ (c.θ n) = 0 := by
    intro ℓ n
    have h0 : (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (c.θ n)) : G) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨Algebra.GrothendieckAddGroup.of n, ?_⟩
      exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) n
    show ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (c.θ n))) = 0
    rw [h0, map_zero]
  obtain ⟨dz, dℓ, h1, h2, h3, h4, h5, h6⟩ := ChartExistence.exists_derivations_of_etale c.θ
    (σ := ULift.{u} (Fin c.m)) _ c.V.ι sB hgt c.ψ c.etale_ψ (c.φ ≫ f) c.pr_comp_ψ
  refine ⟨fun j => dz ⟨j⟩, fun ℓ => dℓ (ℓ' ℓ) (hℓ' ℓ), fun j => ?_, fun ℓ => ?_, fun j l => ?_,
    fun j q => ?_, fun ℓ q => ?_, fun ℓ j => ?_⟩
  · rw [c.comap_eq, ← Scheme.IdealSheafData.comap_comp]
    exact h1 ⟨j⟩
  · rw [c.comap_eq, ← Scheme.IdealSheafData.comap_comp]
    exact h2 (ℓ' ℓ) (hℓ' ℓ)
  · have := h3 ⟨j⟩ ⟨l⟩
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl] at this
      rw [if_pos rfl]
      exact this
    · have hne : (⟨j⟩ : ULift.{u} (Fin c.m)) ≠ ⟨l⟩ := fun h => hjl (ULift.up.inj h)
      rw [if_neg hne] at this
      rw [if_neg hjl]
      exact this
  · exact h4 ⟨j⟩ q
  · have := h5 (ℓ' ℓ) (hℓ' ℓ) q
    rw [Category.assoc] at this
    exact this
  · exact h6 (ℓ' ℓ) (hℓ' ℓ) ⟨j⟩

end MMP
