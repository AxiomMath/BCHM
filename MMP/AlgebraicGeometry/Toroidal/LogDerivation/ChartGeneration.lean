module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.LogDerivationMonomialMultiple
public import MMP.LinearAlgebra.AddMonoidHomBasisExpansion
public import MMP.AlgebraicGeometry.Toroidal.Chart.MonomialNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExt

/-!
# The chart derivations generate the logarithmic derivations

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)` over
a base `(B, D_B)` over a field `k`, with étale maps `φ : U ⟶ W` and
`ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `z_1, …, z_m` and `χ^q` (`q ∈ Q`) for the pullbacks
to `U` along `ψ` of the coordinates of `𝔸^m` and of the monomials of `k[Q]`. Let
`ℓ_1, …, ℓ_d` be a basis of `L = Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)` and let `∂_1, …, ∂_m, δ_1, …, δ_d` be
derivations of `𝒪_U` relative to `B` with `∂_j(z_k) = δ_{jk}`, `∂_j(χ^q) = 0`,
`δ_i(χ^q) = ℓ_i(q) χ^q` and `δ_i(z_k) = 0`.

If `U₁ ⊆ U` is open and `δ` is a derivation of `𝒪_{U₁}` relative to `B` which maps the ideal of
`φ⁻¹(D_W) ∩ U₁` into itself, then there are `c_1, …, c_d ∈ 𝒪(U₁)` with
`δ = ∑_j δ(z_j) ∂_j|_{U₁} + ∑_i c_i δ_i|_{U₁}`.

The proof: `δ(χ^q)` is divisible by `χ^q`, a nonzerodivisor of `𝒪(U₁)`, so
`δ' = δ - ∑_j δ(z_j) ∂_j` satisfies `δ'(χ^q) = c(q) χ^q` for a unique `c(q)`. The map `c` is
additive, vanishes on `θ(ℕ^r)` (whose monomials come from `𝒪_V`) and so expands as
`c = ∑_i c_i ℓ_i`; then `δ' - ∑_i c_i δ_i` kills the `z_k` and `χ^q` and hence vanishes.

## Main results

* `ToroidalChartOverBase.exists_derivation_eq_sum_coord_add_sum`: every derivation of `𝒪_{U₁}`
  relative to `B` preserving the boundary ideal is `∑_j δ(z_j) ∂_j + ∑_i c_i δ_i` on `U₁`.

## Implementation notes

* Derivations of `𝒪_U` (resp. `𝒪_{U₁}`) killing `(f ∘ φ)⁻¹ 𝒪_B` are
  `(PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c` (resp. with
  `U₁.ι ≫ c.φ ≫ f`). Since `f` is a morphism over `k`, they are `k`-linear; for `k = ℂ` these are
  the `ℂ`-derivations of Abramovich–Temkin–Włodarczyk.
* The ideal of `φ⁻¹(D_W) ∩ U₁` is the scheme-theoretic preimage `D_W.comap (U₁.ι ≫ φ)`, and
  "`δ` preserves it" is stated on the ideals of sections over affine opens of `U₁`, as in
  `ToroidalChartOverBase.monomial_dvd_derivation_monomial`.
* The functions `z_j`, `χ^q` and the derivations `∂_j`, `δ_i` live on `U`; they are restricted to
  `U₁` through `U₁.ι.appTop` and the isomorphisms `Scheme.Hom.appIso` of `U₁.ι`. The equality of
  derivations of `𝒪_{U₁}` is stated on the sections over every open of `U₁`.
* The scalar `ℓ_i(q) ∈ k` acts on `Γ(U, 𝒪_U)` through the structure morphism `U ⟶ Spec k`.
* No hypothesis on the characteristic of `k` and no log smoothness of `(W, D_W, f)` is needed.
  Abramovich–Temkin–Włodarczyk work over `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

noncomputable section

namespace GenAux

/-- The linear combination `∑ a_κ D_κ` of derivations of `𝒪_X` with coefficients global sections
of `𝒪_X`. -/
private def lincomb {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ] (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c where
  d {Y} := AddMonoidHom.mk' (fun s => ∑ k, (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) •
      (D k).d (X := Y) s) (fun s t => by
    simp [smul_add, Finset.sum_add_distrib])
  d_mul {Y} s t := by
    simp only [AddMonoidHom.mk'_apply]
    simp only [PresheafOfModulesOfCommRing.Derivation.d_mul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  d_map {Y Y'} h s := by
    simp only [AddMonoidHom.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : X.presheaf.map h (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) =
       X.presheaf.map (homOfLE le_top : Y'.unop ⟶ ⊤).op (a k) := by
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
    rw [(D k).d_map h s]
    erw [PresheafOfModules.map_smul (PresheafOfModulesOfCommRing.unit X.presheaf)]
    exact congrArg (fun r => r • _) h3.symm
  d_app {Y} t := by
    simp only [AddMonoidHom.mk'_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(D k).d_app t, smul_zero]

/-- A derivation of `𝒪_X`, viewed as a map on the rings of sections. -/
private def dR {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (Y : (X.Opens)ᵒᵖ)
    (s : X.presheaf.obj Y) : X.presheaf.obj Y :=
  D.d (X := Y) s

private theorem lincomb_elim_d {X S : Scheme.{u}} (g : X ⟶ S) {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] (a₁ : κ₁ → Γ(X, ⊤)) (a₂ : κ₂ → Γ(X, ⊤))
    (D₁ : κ₁ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (D₂ : κ₂ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (Y : (X.Opens)ᵒᵖ) (s : X.presheaf.obj Y) :
    dR (lincomb g (Sum.elim a₁ a₂) (Sum.elim D₁ D₂)) Y s =
      ∑ j, X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a₁ j) * dR (D₁ j) Y s +
        ∑ i, X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a₂ i) * dR (D₂ i) Y s := by
  have h : dR (lincomb g (Sum.elim a₁ a₂) (Sum.elim D₁ D₂)) Y s =
      ∑ k, X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (Sum.elim a₁ a₂ k) *
        dR (Sum.elim D₁ D₂ k) Y s := rfl
  rw [h, Fintype.sum_sum_type]
  rfl

private theorem res_top {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (op (⊤ : X.Opens)).unop ⟶ ⊤).op a = a := by
  have : (homOfLE le_top : (op (⊤ : X.Opens)).unop ⟶ ⊤).op = 𝟙 _ := rfl
  rw [this]
  erw [X.presheaf.map_id]
  rfl

private theorem exists_lincomb_derivation {X S : Scheme.{u}} (g : X ⟶ S) {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] (a : κ₁ → Γ(X, ⊤)) (n : κ₂ → Γ(X, ⊤))
    (D₁ : κ₁ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (D₂ : κ₂ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c,
      (∀ (Y : (X.Opens)ᵒᵖ) (s : X.presheaf.obj Y), dR D' Y s =
        ∑ j, X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a j) * dR (D₁ j) Y s +
          ∑ i, X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (n i) * dR (D₂ i) Y s) ∧
      ∀ s : Γ(X, ⊤), dR D' (op ⊤) s =
        ∑ j, a j * dR (D₁ j) (op ⊤) s + ∑ i, n i * dR (D₂ i) (op ⊤) s := by
  refine ⟨lincomb g (Sum.elim a n) (Sum.elim D₁ D₂), fun Y s => lincomb_elim_d g a n D₁ D₂ Y s,
    fun s => ?_⟩
  rw [lincomb_elim_d g a n D₁ D₂ (op ⊤) s]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [res_top]
  · exact Finset.sum_congr rfl fun i _ => by rw [res_top]

private theorem der_mul {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) {Y : (X.Opens)ᵒᵖ}
    (a b : X.presheaf.obj Y) :
    dR D Y (a * b) = a * dR D Y b + b * dR D Y a :=
  D.d_mul a b

private theorem cancel_nzd {R : Type*} [CommRing R] {x a b : R} (hx : x ∈ nonZeroDivisors R)
    (h : x * a = x * b) : a = b := by
  have h1 : (a - b) * x = 0 := by rw [sub_mul, mul_comm a x, mul_comm b x, h, sub_self]
  exact sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 hx _ h1)

private theorem nzd_iso {R S : CommRingCat.{u}} (E : R ≅ S) {x : R}
    (hx : x ∈ nonZeroDivisors R) : E.hom x ∈ nonZeroDivisors S := by
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => ?_
  have h2 : E.inv (y * E.hom x) = E.inv y * x := by rw [map_mul, Iso.hom_inv_id_apply]
  have h3 : E.inv y = 0 := mem_nonZeroDivisors_iff_right.1 hx _ (by rw [← h2, hy, map_zero])
  rw [← Iso.inv_hom_id_apply E y, h3, map_zero]

private theorem lift_of_apply {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (x : M →+ G)
    (m : M) : Algebra.GrothendieckAddGroup.lift x (Algebra.GrothendieckAddGroup.of m) = x m := by
  have := Equiv.symm_apply_apply (Algebra.GrothendieckAddGroup.lift (M := M) (G := G)) x
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

/-- An additive map from `Q` to a commutative ring `R`, vanishing on the image of `θ`, is an
`R`-combination `∑ i, κ (ℓ i q) * n i` of the elements of a basis `ℓ` of the `k`-linear forms
on `Qᵍᵖ / θᵍᵖ(Λ)`. -/
public theorem exists_eq_sum_basis_smul_of_additive {k R Q Λ ι : Type*} [Field k] [CommRing R]
    [AddCommMonoid Q] [AddCommMonoid Λ] [Fintype ι] (κ : k →+* R) (θ : Λ →+ Q)
    (ℓ : Module.Basis ι k ((Algebra.GrothendieckAddGroup Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).range) →+ k))
    (cf : Q → R) (hadd : ∀ q q', cf (q + q') = cf q + cf q') (hθ : ∀ l, cf (θ l) = 0) :
    ∃ n : ι → R, ∀ q,
      cf q = ∑ i, κ (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * n i := by
  letI : Module k R := Module.compHom _ κ
  let cQ : Q →+ R := AddMonoidHom.mk' cf hadd
  let cG := Algebra.GrothendieckAddGroup.lift cQ
  have hcG : ∀ q, cG (Algebra.GrothendieckAddGroup.of q) = cf q :=
    fun q => lift_of_apply cQ q
  have hcomp : cG.comp (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) = 0 := by
    refine Algebra.GrothendieckAddGroup.lift.symm.injective ?_
    simp only [Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun l => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    rw [lift_of_apply, AddMonoidHom.comp_apply, hcG, hθ]
  let cbar := QuotientAddGroup.lift (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).range cG (by
    rintro _ ⟨x, rfl⟩
    exact AddMonoidHom.mem_ker.2 (DFunLike.congr_fun hcomp x))
  have hcbar : ∀ q, cbar (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) = cf q :=
    hcG
  obtain ⟨n, hn⟩ := AddMonoidHom.exists_eq_sum_basis_smul ℓ cbar
  exact ⟨n, fun q => by rw [← hcbar q, hn]; rfl⟩

/-- The restriction of a derivation of `𝒪_U` to an open `U₁ ⊆ U`. -/
private theorem exists_restrict {U S : Scheme.{u}} (U₁ : U.Opens) (h : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation h.c) :
    ∃ R : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ h).c,
      (∀ (V : U₁.toScheme.Opens) (s : Γ(U₁.toScheme, V)),
        R.d (X := op V) s =
          (U₁.ι.appIso V).hom (D.d (X := op (U₁.ι ''ᵁ V)) ((U₁.ι.appIso V).inv s))) ∧
      ∀ x : Γ(U, ⊤), dR R (op ⊤) (U₁.ι.appTop x) = U₁.ι.appTop (D.d (X := op ⊤) x) := by
  obtain ⟨R, hR, -⟩ := Etale.existsUnique_derivation_extension U₁.ι h D
  refine ⟨R, fun V s => ?_, fun x => hR ⊤ x⟩
  have h1 := hR (U₁.ι ''ᵁ V) ((U₁.ι.appIso V).inv s)
  have e1 : (U₁.ι.appIso V).hom ((U₁.ι.appIso V).inv s) = s :=
    Iso.inv_hom_id_apply _ _
  generalize (U₁.ι.appIso V).inv s = a at h1 e1
  subst e1
  rw [Scheme.Hom.appIso_hom, CommRingCat.comp_apply]
  erw [R.d_map, h1]
  rfl

private theorem appLE_top_eq {S : Scheme.{u}} (V : S.Opens) (y : Γ(S, V)) (h : ⊤ ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ h y = V.topIso.inv y := by
  rw [Scheme.Opens.topIso_inv]
  simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, CommRingCat.comp_apply,
    Scheme.Opens.toScheme_presheaf_map]
  erw [← S.presheaf.map_comp]
  rfl

private theorem appLE_top_top {X Y : Scheme.{u}} (p : X ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ ⊤) (x) :
    p.appLE ⊤ ⊤ h x = p.appTop x := by
  have : (homOfLE h).op = 𝟙 _ := rfl
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, this]
  erw [X.presheaf.map_id]
  rfl

private theorem appTop_spec_mapDomain {k : Type u} [Field k] {Λ Q : Type u} [AddCommMonoid Λ]
    [AddCommMonoid Q] (θ : Λ →+ Q) (l : Λ) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.of' k Λ l)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q (θ l)) := by
  have := congrArg (fun m => m (AddMonoidAlgebra.of' k Λ l)) (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  congr 1
  simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.mapDomain_single]

private theorem der_kills {X S : Scheme.{u}} (g : X ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (V : S.Opens)
    (p : X ⟶ V.toScheme) (hp : p ≫ V.ι = g) (x : Γ(V.toScheme, ⊤)) :
    D.d (X := op ⊤) (p.appTop x) = 0 := by
  subst hp
  have hx : x = V.topIso.inv (V.topIso.hom x) := (Iso.hom_inv_id_apply _ _).symm
  generalize V.topIso.hom x = y at hx
  subst hx
  rw [← appLE_top_eq V y (by simp)]
  have h2 : p.appTop (V.ι.appLE V ⊤ (by simp) y) = (p ≫ V.ι).appLE V ⊤ (by simp) y := by
    rw [← Scheme.Hom.appLE_comp_appLE p V.ι V ⊤ ⊤ (by simp) (by simp), CommRingCat.comp_apply]
    exact (appLE_top_top p (by simp) _).symm
  rw [h2]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  erw [D.d_map]
  have := D.d_app (X := op V) y
  erw [this]
  exact map_zero _

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The map `V → 𝔸^r` of the base chart. -/
private abbrev aMor (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤))

/-- The map `𝔸_Q → 𝔸^r`. -/
private abbrev bMor (c : ToroidalChartOverBase sB DB f DW w) :
    Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))

/-- The map `U → 𝔸_Q`. -/
private abbrev prQ (c : ToroidalChartOverBase sB DB f DW w) :
    c.U ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)) :=
  c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (aMor c) (bMor c)

/-- The map `U → V`. -/
private abbrev prV (c : ToroidalChartOverBase sB DB f DW w) : c.U ⟶ c.V.toScheme :=
  c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (aMor c) (bMor c)

private theorem der_kills_theta (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (D : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c)
    (l : ULift.{u} (Fin c.r) →₀ ℕ) :
    D.d (X := op ⊤) (U₁.ι.appTop ((prQ c).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q (c.θ l))))) = 0 := by
  have hc := pullback.condition (f := aMor c) (g := bMor c)
  let y := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).inv
    (AddMonoidAlgebra.of' k _ l)
  have h1 : (bMor c).appTop y = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q (c.θ l)) := appTop_spec_mapDomain c.θ l
  rw [← h1]
  have h2 : U₁.ι.appTop ((prQ c).appTop ((bMor c).appTop y)) =
      (U₁.ι ≫ prV c).appTop ((aMor c).appTop y) := by
    have e : prQ c ≫ bMor c = prV c ≫ aMor c :=
      congrArg (fun m => c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (aMor c) (bMor c)) ↘ _) ≫ m)
        hc.symm
    have := congrArg (fun m => (U₁.ι ≫ m).appTop y) e
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this ⊢
    exact this
  rw [h2]
  exact der_kills _ D c.V (U₁.ι ≫ prV c)
    (by rw [Category.assoc]; exact congrArg (U₁.ι ≫ ·) c.pr_comp_ψ) _

private theorem prQ_mul (c : ToroidalChartOverBase sB DB f DW w) (q q' : c.Q) :
    (prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q (q + q'))) =
      (prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q)) *
      (prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q')) := by
  have : AddMonoidAlgebra.of' k c.Q (q + q') =
      AddMonoidAlgebra.of' k c.Q q * AddMonoidAlgebra.of' k c.Q q' := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [this, map_mul, map_mul]

private theorem nzd_chi (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens) (q : c.Q) :
    U₁.ι.appTop ((prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q q))) ∈ nonZeroDivisors Γ(U₁.toScheme, ⊤) := by
  have h := ToroidalChartOverBase.monomial_mem_nonZeroDivisors c (U₁.ι ''ᵁ ⊤) q
  have hE := nzd_iso (U₁.ι.appIso ⊤) h
  convert hE using 1
  have hle : (⊤ : U₁.toScheme.Opens) ≤ U₁.ι ⁻¹ᵁ (U₁.ι ''ᵁ ⊤) := by simp
  have e1 : (U₁.ι.appIso ⊤).hom = U₁.ι.appLE (U₁.ι ''ᵁ ⊤) ⊤ hle := by
    rw [Scheme.Hom.appIso_hom]; rfl
  have h3 := Scheme.Hom.appLE_comp_appLE U₁.ι (prQ c) ⊤ (U₁.ι ''ᵁ ⊤) ⊤ le_top hle
  have h4 := congrArg (fun m => m ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
    (AddMonoidAlgebra.of' k c.Q q))) (congrArg CommRingCat.Hom.hom h3)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h4
  rw [e1, h4, appLE_top_top]
  rfl

private theorem exists_coeff (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c)
    (hδ : ∀ V : U₁.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V,
      δ.d (X := op V.1) a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V) (q : c.Q) :
    ∃ a : Γ(U₁.toScheme, ⊤), δ.d (X := op ⊤) (U₁.ι.appTop ((prQ c).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))) =
      U₁.ι.appTop ((prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q))) * a := by
  obtain ⟨a, ha⟩ := ToroidalChartOverBase.monomial_dvd_derivation_monomial c U₁
    (U₁.ι ≫ c.φ ≫ f) δ hδ q
  exact ⟨a, ha⟩

private abbrev chiRestrict (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (q : c.Q) : Γ(U₁.toScheme, ⊤) :=
  U₁.ι.appTop ((prQ c).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
    (AddMonoidAlgebra.of' k c.Q q)))

private theorem cf_add (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c)
    (cf : c.Q → Γ(U₁.toScheme, ⊤))
    (hcf : ∀ q, dR δ (op ⊤) (chiRestrict c U₁ q) = chiRestrict c U₁ q * cf q) (q q' : c.Q) :
    cf (q + q') = cf q + cf q' := by
  have hm : chiRestrict c U₁ (q + q') = chiRestrict c U₁ q * chiRestrict c U₁ q' := by
    unfold chiRestrict
    rw [prQ_mul, map_mul]
  refine cancel_nzd (nzd_chi c U₁ (q + q')) ?_
  calc chiRestrict c U₁ (q + q') * cf (q + q')
      = dR δ (op ⊤) (chiRestrict c U₁ (q + q')) := (hcf (q + q')).symm
    _ = chiRestrict c U₁ q * (chiRestrict c U₁ q' * cf q') +
        chiRestrict c U₁ q' * (chiRestrict c U₁ q * cf q) := by
      rw [hm, der_mul, hcf q, hcf q']
    _ = chiRestrict c U₁ (q + q') * (cf q + cf q') := by rw [hm]; ring

private theorem cf_theta (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c)
    (cf : c.Q → Γ(U₁.toScheme, ⊤))
    (hcf : ∀ q, dR δ (op ⊤) (chiRestrict c U₁ q) = chiRestrict c U₁ q * cf q)
    (l : ULift.{u} (Fin c.r) →₀ ℕ) : cf (c.θ l) = 0 := by
  refine cancel_nzd (nzd_chi c U₁ (c.θ l)) ?_
  rw [mul_zero]
  exact (hcf (c.θ l)).symm.trans (der_kills_theta c U₁ δ l)

end GenAux

/-- **The chart derivations generate.** Let `c` be a toroidal chart over a field `k`, `(ℓ_i)` a
basis of `Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`, and `∂_j = dz j`, `δ_i = dℓ i` derivations of `𝒪_U`
relative to `B` with `∂_j(z_k) = δ_{jk}`, `∂_j(χ^q) = 0`, `δ_i(χ^q) = ℓ_i(q) χ^q` and
`δ_i(z_k) = 0`. If `U₁ ⊆ U` is open and `δ` is a derivation of `𝒪_{U₁}` relative to `B` mapping
the ideal of `φ⁻¹(D_W) ∩ U₁` into itself, then there are `e_i ∈ 𝒪(U₁)` with
`δ = ∑_j δ(z_j) ∂_j|_{U₁} + ∑_i e_i δ_i|_{U₁}`. -/
@[mmp "lem_tzn1_log_derivations_chart_generation"]
public theorem ToroidalChartOverBase.exists_derivation_eq_sum_coord_add_sum {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    {ι : Type*} [Fintype ι] :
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
    ∀ (ℓ : Module.Basis ι k (G →+ k))
      (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
      (dℓ : ι → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) →
      (∀ i q, (dℓ i).d (X := op ⊤) (χ q) =
        const (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q) →
      (∀ i j, (dℓ i).d (X := op ⊤) (z j) = 0) →
      ∀ (U₁ : c.U.Opens)
        (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation
          (U₁.ι ≫ c.φ ≫ f).c),
        (∀ V : U₁.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V,
          δ.d (X := op V.1) a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V) →
        ∃ e : ι → Γ(U₁.toScheme, ⊤), ∀ (V : U₁.toScheme.Opens) (s : Γ(U₁.toScheme, V)),
          δ.d (X := op V) s =
            ∑ j, U₁.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op
                (δ.d (X := op ⊤) (U₁.ι.appTop (z j))) *
              (U₁.ι.appIso V).hom
                ((dz j).d (X := op (U₁.ι ''ᵁ V)) ((U₁.ι.appIso V).inv s)) +
            ∑ i, U₁.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (e i) *
              (U₁.ι.appIso V).hom
                ((dℓ i).d (X := op (U₁.ι ''ᵁ V)) ((U₁.ι.appIso V).inv s)) := by
  intro χ z const G ℓ dz dℓ hz1 hz2 hℓ1 hℓ2 U₁ δ hδ
  choose Rz hRz using fun j : Fin c.m => GenAux.exists_restrict U₁ (c.φ ≫ f) (dz j)
  choose Rℓ hRℓ using fun i : ι => GenAux.exists_restrict U₁ (c.φ ≫ f) (dℓ i)
  choose cf hcf using fun q : c.Q => GenAux.exists_coeff c U₁ δ hδ q
  have hcf' : ∀ q, GenAux.dR δ (op ⊤) (U₁.ι.appTop (χ q)) = U₁.ι.appTop (χ q) * cf q :=
    hcf
  let κ : k →+* Γ(U₁.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (U₁.ι ≫ c.φ ≫ f ≫ sB).appTop).hom
  obtain ⟨n, hcfn⟩ := GenAux.exists_eq_sum_basis_smul_of_additive κ c.θ ℓ cf
    (GenAux.cf_add c U₁ δ cf hcf) (GenAux.cf_theta c U₁ δ cf hcf)
  obtain ⟨D', hD', hD'top⟩ := GenAux.exists_lincomb_derivation (U₁.ι ≫ c.φ ≫ f)
    (fun j => GenAux.dR δ (op ⊤) (U₁.ι.appTop (z j))) n Rz Rℓ
  have hRz_z : ∀ j l, GenAux.dR (Rz j) (op ⊤) (U₁.ι.appTop (z l)) = if j = l then 1 else 0 := by
    intro j l
    rw [(hRz j).2, hz1 j l]
    split_ifs <;> simp
  have hRz_χ : ∀ j q, GenAux.dR (Rz j) (op ⊤) (U₁.ι.appTop (χ q)) = 0 := fun j q => by
    rw [(hRz j).2, hz2 j q]; exact map_zero _
  have hRℓ_z : ∀ i j, GenAux.dR (Rℓ i) (op ⊤) (U₁.ι.appTop (z j)) = 0 := fun i j => by
    rw [(hRℓ i).2, hℓ2 i j]; exact map_zero _
  have hRℓ_χ : ∀ i q, GenAux.dR (Rℓ i) (op ⊤) (U₁.ι.appTop (χ q)) =
      κ (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) *
        U₁.ι.appTop (χ q) := fun i q => by
    rw [(hRℓ i).2, hℓ1 i q, map_mul]; rfl
  have hz : ∀ j : Fin c.m, GenAux.dR δ (op ⊤) (U₁.ι.appTop (z j)) =
      GenAux.dR D' (op ⊤) (U₁.ι.appTop (z j)) := by
    intro j
    rw [hD'top]
    simp only [hRz_z, hRℓ_z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  have hχ : ∀ q : c.Q, GenAux.dR δ (op ⊤) (U₁.ι.appTop (χ q)) =
      GenAux.dR D' (op ⊤) (U₁.ι.appTop (χ q)) := by
    intro q
    rw [hD'top]
    simp only [hRz_χ, hRℓ_χ, mul_zero, Finset.sum_const_zero, zero_add]
    rw [hcf' q, hcfn q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have heq : δ = D' := ToroidalChartOverBase.derivation_ext c U₁ δ D' hz hχ
  subst heq
  refine ⟨n, fun V s => (hD' (op V) s).trans ?_⟩
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · exact congrArg (HMul.hMul _) ((hRz j).1 V s)
  · exact congrArg (HMul.hMul _) ((hRℓ i).1 V s)

end

end MMP
