module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.MonoidSplitting
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.Character
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.RootChart
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.MonoidUnitRootsEtale
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.Boundary
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.LiftFixedPoint
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelFibreProductEquivariant
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelFixedPoint

/-!
# Removing base coordinates that are units of the chart monoid

Let `H` be a finite diagonalizable group, `(V, u_1, …, u_r)` a base chart (`IsBaseChart`) with `V`
affine, `P` a toric monoid, `θ : ℕ^r → P` a homomorphism with `θᵍᵖ` injective, `χ : P → X(H)` a
homomorphism with `χ ∘ θ = 0` and `m ≥ 0`. Let `H` act on the model `M = V ×_{𝔸^r} 𝔸_P × 𝔸^m`
through `χ` on the monomials `χ^p` and trivially on `V` and `𝔸^m`, and let `y ∈ M` be a closed
point fixed by `H`. Put `J = {j : θ(e_j) ∈ P^×}` and `I = {1, …, r} ∖ J`, and
`V' = V ∖ ⋃_{j ∈ J} V(u_j)`. Then the base coordinates `u_j`, `j ∈ J`, can be removed from the
chart: there are a toric monoid `P°`, a homomorphism `θ° : ℕ^I → P°` with `(θ°)ᵍᵖ` injective and no
`θ°(e_i)` a unit, `χ° : P° → X(H)` with `χ° ∘ θ° = 0`, and an `H`-scheme `M̃` with an `H`-fixed
closed point `ỹ` and `H`-equivariant étale morphisms `α : M̃ → M` and
`β : M̃ → M° = V' ×_{𝔸^I} 𝔸_{P°} × 𝔸^m`, where `H` acts on `M°` through `χ°`, such that `α(ỹ) = y`,
`pr_V ∘ α = pr_{V'} ∘ β` and `α⁻¹(∂M) = β⁻¹(∂M°)`.

## Main results

* `IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit`: the base coordinates `u_j` with
  `θ(e_j)` a unit of `P` can be removed from an `H`-equivariant model, up to an equivariant étale
  roof.

## Implementation notes

* `H` is the diagonalizable group `Spec k[N]` of a finite abelian group `N = X(H)`, viewed over
  `Spec k`; actions are `CategoryTheory.ModObj` structures, equivariance is
  `CategoryTheory.IsModHom`, closed points are `k`-points, and a `k`-point `w` is fixed by `H`
  when the orbit map `H → X, h ↦ h · w` is the constant map at `w`.
* The models `M` and `M°`, their boundaries and the projections `pr_V : M → V ⊆ B`, `ϖ : M → 𝔸_P`
  are written as in `IsBaseChart.isLogSmoothOver_toroidalModel`. An action of `H` on a model
  "through `χ`" is described by the properties that determine it: it commutes with the projection
  to `V`, the pullback `ϖ^* χ^p` of every monomial is homogeneous of degree `χ(p)`
  (`homogeneousSections`), and the coordinates `z_j` of `𝔸^m` are invariant.
* `J` and `I` are subsets of `ULift (Fin r)`; `ℕ^I` is `I →₀ ℕ`, so `𝔸^I = Spec k[ℕ^I]` is the
  spectrum of the polynomial ring `MvPolynomial I k`. The open `V'` is
  `V ⊓ ⨅_{j ∈ J} D(u_j)`, and `u_I : V' → 𝔸^I` is given by the restrictions of the `u_i`,
  `i ∈ I`.
* `M̃` is a scheme over `Spec k` and `α`, `β` are morphisms over `Spec k`; this is implied by
  `pr_V ∘ α = pr_{V'} ∘ β`. The boundary identity is an equality of ideal sheaves; both sides are
  preimages of reduced closed subschemes under étale morphisms.
* Abramovich and Karu work over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

open scoped TensorProduct

namespace MMP

private lemma exists_addUnit_of_mem_closure_units {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P) {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun j : {j : ι // IsAddUnit (θ (Finsupp.single j 1))} ↦
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1)))) :
    ∃ w : AddUnits P, (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨w, hw⟩ := k.2
    exact ⟨w, by rw [hw]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [TensorProduct.tmul_add]⟩
  | neg x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by simp [TensorProduct.tmul_neg]⟩

private lemma appTop_specMap_inv' {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of S)).inv (φ x) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  exact (congrArg (fun g => g.hom x) this).symm

/-- A morphism of models over the monoid homomorphism `g` pulls back the monomial `χ^q` to the
monomial `χ^{g q}`. -/
private lemma appTop_of'_comp {k : Type u} [CommRing k] {Q Q' : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q'] (g : Q →+ Q') {X Y : Scheme.{u}} (α : X ⟶ Y)
    (prQ : Y ⟶ Spec (.of (AddMonoidAlgebra k Q))) (prQ' : X ⟶ Spec (.of (AddMonoidAlgebra k Q')))
    (h : α ≫ prQ = prQ' ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g)))
    (q : Q) :
    α.appTop (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))) =
    prQ'.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q'))).inv
      (AddMonoidAlgebra.of' k Q' (g q))) := by
  have h2 := congrArg (fun f => f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
  rw [h2, appTop_specMap_inv']
  congr 2
  simp [AddMonoidAlgebra.of']

private lemma mem_homogeneousSections_congr {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {χ χ' : M} (h : χ = χ') {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] {V : X.left.Opens}
    {s : Γ(X.left, V)} (hs : s ∈ homogeneousSections χ X V) : s ∈ homogeneousSections χ' X V :=
  h ▸ hs

private lemma mem_homogeneousSections_of_eq {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {χ : M} {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] {V : X.left.Opens}
    {s s' : Γ(X.left, V)} (h : s' = s) (hs : s ∈ homogeneousSections χ X V) :
    s' ∈ homogeneousSections χ X V :=
  h ▸ hs

/-- Two preimages of ideal sheaves along morphisms that factor through a common `q` agree when
the ideal sheaves agree after pulling back along the factors. -/
private lemma comap_comap_eq_of_comp_eq {X M₁ M₂ Z Y₁ Y₂ : Scheme.{u}}
    (I₁ : Y₁.IdealSheafData) (I₂ : Y₂.IdealSheafData) (α : X ⟶ M₁) (β : X ⟶ M₂)
    (p₁ : M₁ ⟶ Y₁) (p₂ : M₂ ⟶ Y₂) (q : X ⟶ Z) (γ₁ : Z ⟶ Y₁) (γ₂ : Z ⟶ Y₂)
    (h₁ : α ≫ p₁ = q ≫ γ₁) (h₂ : β ≫ p₂ = q ≫ γ₂) (hI : I₁.comap γ₁ = I₂.comap γ₂) :
    (I₁.comap p₁).comap α = (I₂.comap p₂).comap β := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h₁, h₂,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hI]

private lemma isUnit_of'_addUnit {k : Type u} [CommRing k] {P : Type u} [AddCommMonoid P]
    (w : AddUnits P) : IsUnit (AddMonoidAlgebra.of' k P (w : P)) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k P ((-w : AddUnits P) : P)) ?_
  simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  rfl

private theorem basicOpen_prod_eq' {B : Scheme.{u}} (V : B.Opens) {ι : Type u} (u : ι → Γ(B, V))
    (S : Finset ι) :
    B.basicOpen (∏ j ∈ S, u j) = V ⊓ ⨅ j ∈ S, B.basicOpen (u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_of_isUnit B isUnit_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul, ih, Finset.iInf_insert]
    exact inf_left_comm _ _ _

private theorem isAffineOpen_inf_iInf {B : Scheme.{u}} {V : B.Opens} (hV : IsAffineOpen V)
    {ι : Type u} [Finite ι] (u : ι → Γ(B, V)) (p : ι → Prop) :
    IsAffineOpen (V ⊓ ⨅ (j : ι) (_ : p j), B.basicOpen (u j)) := by
  classical
  haveI := Fintype.ofFinite ι
  have : (V ⊓ ⨅ (j : ι) (_ : p j), B.basicOpen (u j)) =
      B.basicOpen (∏ j ∈ Finset.univ.filter p, u j) := by
    rw [basicOpen_prod_eq']
    congr 1
    refine iInf_congr fun j => ?_
    by_cases hj : p j <;> simp [hj]
  rw [this]
  exact hV.basicOpen _

/-- **Removing base coordinates that are units of the chart monoid.** Let `H = Spec k[N]`
(`N` finite) act on the model `M = V ×_{𝔸^r} 𝔸_P × 𝔸^m` of a base chart `(V, u)` with `V` affine,
`θ : ℕ^r → P` injective on group completions, through `χ : P → N` (`χ ∘ θ = 0`) on the `χ^p` and
trivially on `V` and `𝔸^m`, and let `y` be an `H`-fixed `k`-point of `M`. Let
`I = {i : θ(e_i) ∉ P^×}` and `V' = V ⊓ ⨅_{θ(e_j) ∈ P^×} D(u_j)`. Then there are a toric monoid `P°`
with `θ° : ℕ^I → P°` (injective on group completions, no `θ°(e_i)` a unit), `χ° : P° → N` with
`χ° ∘ θ° = 0`, an action of `H` on `M° = V' ×_{𝔸^I} 𝔸_{P°} × 𝔸^m` through `χ°`, and an `H`-scheme
`M̃` with an `H`-fixed `k`-point `ỹ` and `H`-equivariant étale morphisms `α : M̃ ⟶ M`,
`β : M̃ ⟶ M°` with `α(ỹ) = y`, `pr_V ∘ α = pr_{V'} ∘ β` and `α⁻¹(∂M) = β⁻¹(∂M°)`. -/
@[mmp "lem_tzn1_qt_drop_units"]
public theorem IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (hVaff : IsAffineOpen V)
    (P : Type u) [AddCommMonoid P] [IsToricAddMonoid P] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ P)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)))
    (χ : P →+ N) (hχ : χ.comp θ = 0) (m : ℕ) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^r` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V ⊆ B`
    let prV : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ B :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : M ⟶ 𝔸_P`
    let prP : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∀ [ModObj G (Over.mk (prV ≫ sB))],
      -- `H` acts trivially on `V`
      (ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd G (Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
      -- `H` acts on `χ^p` through the character `χ(p)`
      (∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) (Over.mk (prV ≫ sB)) ⊤) →
      -- `H` acts trivially on `𝔸^m`
      (∀ j : ULift.{u} (Fin m), AffineSpace.coord (pullback a c) j ∈
          homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤) →
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB),
      -- `y` is fixed by `H`
      lift (𝟙 G) (toUnit G ≫ y) ≫ ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) =
          toUnit G ≫ y →
      -- the open `V' = V ∖ ⋃_{j ∈ J} V(u_j)`
      let V' : B.Opens :=
        V ⊓ ⨅ (j : ULift.{u} (Fin r)) (_ : IsAddUnit (θ (Finsupp.single j 1))),
          B.basicOpen (u j.down)
      -- the index set `I = {i : θ(e_i) ∉ P^×}`
      let I := {i : ULift.{u} (Fin r) // ¬ IsAddUnit (θ (Finsupp.single i 1))}
      -- the morphism `u_I : V' ⟶ 𝔸^I`
      let a' : V'.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (I →₀ ℕ))) :=
        V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : I ↦ V'.topIso.inv
              (B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u i.1.down))) :
            CommRingCat.of (AddMonoidAlgebra k (I →₀ ℕ)) ⟶ Γ(V'.toScheme, ⊤))
      ∃ (P' : Type u) (_ : AddCommMonoid P') (_ : IsToricAddMonoid P') (θ' : (I →₀ ℕ) →+ P'),
        Function.Injective (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := P')).comp θ')) ∧
        (∀ i : I, ¬ IsAddUnit (θ' (Finsupp.single i 1))) ∧
      ∃ χ' : P' →+ N, χ'.comp θ' = 0 ∧
        -- the morphism `𝔸_{P°} ⟶ 𝔸^I` induced by `θ°`
        let c' : Spec (.of (AddMonoidAlgebra k P')) ⟶ Spec (.of (AddMonoidAlgebra k (I →₀ ℕ))) :=
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))
        -- the projection `pr_{V'} : M° ⟶ V' ⊆ B`
        let prV' : 𝔸(ULift.{u} (Fin m); pullback a' c') ⟶ B :=
          (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.fst a' c' ≫ V'.ι
        -- the projection `ϖ° : M° ⟶ 𝔸_{P°}`
        let prP' : 𝔸(ULift.{u} (Fin m); pullback a' c') ⟶ Spec (.of (AddMonoidAlgebra k P')) :=
          (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.snd a' c'
        -- `H` acts on `M°` through `χ°`
        ∃ (_ : ModObj G (Over.mk (prV' ≫ sB))),
          (ModObj.smul (M := G) (X := Over.mk (prV' ≫ sB))).left ≫
              (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.fst a' c' =
            (snd G (Over.mk (prV' ≫ sB))).left ≫
              (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.fst a' c' ∧
          (∀ p : P', prP'.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P'))).inv
              (AddMonoidAlgebra.of' k P' p)) ∈
            homogeneousSections (χ' p) (Over.mk (prV' ≫ sB)) ⊤) ∧
          (∀ j : ULift.{u} (Fin m), AffineSpace.coord (pullback a' c') j ∈
              homogeneousSections (0 : N) (Over.mk (prV' ≫ sB)) ⊤) ∧
        -- the roof `M ⟵ M̃ ⟶ M°`
        ∃ (Mt : Over (Spec (.of k))) (_ : ModObj G Mt) (yt : 𝟙_ (Over (Spec (.of k))) ⟶ Mt)
          (α : Mt ⟶ Over.mk (prV ≫ sB)) (β : Mt ⟶ Over.mk (prV' ≫ sB)),
          lift (𝟙 G) (toUnit G ≫ yt) ≫ ModObj.smul (M := G) (X := Mt) = toUnit G ≫ yt ∧
          Etale α.left ∧ IsModHom G α ∧ Etale β.left ∧ IsModHom G β ∧
          yt ≫ α = y ∧ α.left ≫ prV = β.left ≫ prV' ∧
          ((monoidToricBoundary k P).comap prP).comap α.left =
            ((monoidToricBoundary k P').comap prP').comap β.left := by
  intro G a c prV prP inst h1 h2 h3 y hy V' I a'
  classical
  obtain ⟨n, hn, S, hS, hSnu, hinj, himg⟩ :=
    IsToricAddMonoid.exists_injOn_add_image_eq_of_isAddUnit θ hθ
  haveI := hS
  have hPo : ∀ i : ULift.{u} (Fin r), ¬ IsAddUnit (θ (Finsupp.single i 1)) →
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1)) ∈ S :=
    fun i hi => (hSnu i hi).fst
  have hNk : IsUnit (n : k) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hn.ne')
  have hfix := (toroidalModel_isFixed_iff sB V (fun i : ULift.{u} (Fin r) => u i.down) P θ χ
    (ULift.{u} (Fin m)) h1 h2 h3 y).1 hy
  have hχunit : ∀ p : P, IsAddUnit p → χ p = 0 := by
    intro p hp
    obtain ⟨w, rfl⟩ := hp
    refine hfix _ ?_
    haveI : Nontrivial Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
    exact ((((isUnit_of'_addUnit (k := k) w).map
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv.hom).map
      prP.appTop.hom).map y.left.appTop.hom).ne_zero
  let ιP : P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
    (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
      Algebra.GrothendieckAddGroup.of
  let ΘJ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    AddSubgroup.closure (Set.range fun j : {j : ULift.{u} (Fin r) //
        IsAddUnit (θ (Finsupp.single j 1))} ↦
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1)))
  let T : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    ΘJ.comap (nsmulAddMonoidHom n)
  let Q : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    AddMonoidHom.mrange ιP ⊔ T.toAddSubmonoid
  have hbij : Set.BijOn (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
        (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2)
      ((S : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ
        (T : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)))
      (Q : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) := by
    have himg' : (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
          (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2) ''
        ((S : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ
          (T : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))) =
        (Q : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) := by
      refine (himg.trans ?_)
      ext x
      constructor
      · rintro ⟨p, t, ht, rfl⟩
        exact AddSubmonoid.mem_sup.2 ⟨ιP p, ⟨p, rfl⟩, t, ht, rfl⟩
      · intro hx
        obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
        obtain ⟨p, rfl⟩ := hy
        exact ⟨p, z, hz, rfl⟩
    refine Set.BijOn.mk ?_ hinj ?_
    · rw [← himg']
      exact Set.mapsTo_image _ _
    · exact himg'.ge
  have hΘ : ∀ x ∈ ΘJ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x :=
    fun x hx => exists_addUnit_of_mem_closure_units θ hx
  obtain ⟨hSQ, hinjo, χ', hχ'j, hχ'T, hχ'θ⟩ :=
    IsToricAddMonoid.exists_extend_of_isAddUnit_eq_zero θ hθ hn S hPo χ hχunit hbij.mapsTo
  let θo : (I →₀ ℕ) →+ S :=
    Finsupp.liftAddHom fun i : I ↦ multiplesHom S ⟨_, hPo i.1 i.2⟩
  refine ⟨↥S, inferInstance, hS, θo, hinjo, ?_, χ'.comp (AddSubmonoid.inclusion hSQ), hχ'θ hχ, ?_⟩
  · intro i
    have : θo (Finsupp.single i 1) = ⟨_, hPo i.1 i.2⟩ := by simp [θo]
    rw [this]
    exact (hSnu i.1 i.2).snd
  intro c' prV' prP'
  have hV'aff : IsAffineOpen V' :=
    isAffineOpen_inf_iInf hVaff (fun i : ULift.{u} (Fin r) => u i.down)
      (fun j => IsAddUnit (θ (Finsupp.single j 1)))
  obtain ⟨instM, hM1, hM2, hM3⟩ := exists_modObj_toroidalModel_through sB hV'aff
    (fun i : I => B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u i.1.down)) θo
    (ULift.{u} (Fin m)) (χ'.comp (AddSubmonoid.inclusion hSQ)) (hχ'θ hχ)
  refine ⟨instM, hM1, hM2, hM3, ?_⟩
  let j : P →+ Q :=
    (AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange ιP ≤ Q)).comp ιP.mrangeRestrict
  have hχ'j' : ∀ p : P, χ' (j p) = χ p := fun p => DFunLike.congr_fun hχ'j p
  have hχ'T' : ∀ t (ht : t ∈ T), χ' ⟨t, (le_sup_right : T.toAddSubmonoid ≤ Q) ht⟩ = 0 :=
    fun t ht => DFunLike.congr_fun hχ'T ⟨t, ht⟩
  have hχ'θ' : χ'.comp (j.comp θ) = 0 := by
    refine AddMonoidHom.ext fun x => ?_
    show χ' (j (θ x)) = 0
    rw [hχ'j']
    exact DFunLike.congr_fun hχ x
  obtain ⟨instMt, hMt1, hMt2, hMt3⟩ := exists_modObj_toroidalModel_through sB hVaff
    (fun i : ULift.{u} (Fin r) => u i.down) (j.comp θ) (ULift.{u} (Fin m)) χ' hχ'θ'
  obtain ⟨β₀, hβet, hβV, hβP, hβz⟩ := exists_etale_pullback_addSubmonoid_sup_of_bijOn sB hVaff u
    {j | IsAddUnit (θ (Finsupp.single j 1))} θ hθ (N := n) hNk.ne_zero S
    (fun i hi => hPo i hi) m hbij
  obtain ⟨α₀, hα1, hα2, hα3, hαpb, hαet⟩ :=
    exists_isPullback_affineSpace_pullback_mapDomain sB V (fun i : ULift.{u} (Fin r) => u i.down)
      θ j (ULift.{u} (Fin m))
  have hρet : Etale (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k j))) :=
    IsToricAddMonoid.etale_spec_map_mapDomainRingHom_sup_comap_nsmul k ΘJ hΘ n hNk
  have hαet' := hαet hρet
  let ĉ : Spec (.of (AddMonoidAlgebra k Q)) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (j.comp θ)))
  let prVt : 𝔸(ULift.{u} (Fin m); pullback a ĉ) ⟶ B :=
    (𝔸(ULift.{u} (Fin m); pullback a ĉ) ↘ pullback a ĉ) ≫ pullback.fst a ĉ ≫ V.ι
  let prQt : 𝔸(ULift.{u} (Fin m); pullback a ĉ) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
    (𝔸(ULift.{u} (Fin m); pullback a ĉ) ↘ pullback a ĉ) ≫ pullback.snd a ĉ
  have hαV : α₀ ≫ prV = prVt := by
    simp only [prV, prVt]
    exact (reassoc_of% hα1) V.ι
  have hβV' : β₀ ≫ prV' = prVt := hβV
  have hβP' : β₀ ≫ prP' = prQt ≫ Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ))) := by
    simp only [prP', prQt, Category.assoc]
    exact hβP hSQ
  let Mt : Over (Spec (.of k)) := Over.mk (prVt ≫ sB)
  have hαw : α₀ ≫ prV ≫ sB = prVt ≫ sB := by rw [← Category.assoc, hαV]
  have hβw : β₀ ≫ prV' ≫ sB = prVt ≫ sB :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sB) hβV')
  let α' : Mt ⟶ Over.mk (prV ≫ sB) := Over.homMk α₀ hαw
  let β' : Mt ⟶ Over.mk (prV' ≫ sB) := Over.homMk β₀ hβw
  have hαmod : IsModHom G α' := by
    refine (isModHom_model_of_mem_homogeneousSections sB hVaff
      (fun i : ULift.{u} (Fin r) => u i.down) (fun i : ULift.{u} (Fin r) => u i.down) θ (j.comp θ)
      χ m) h1 h2 h3 hMt1 hMt3 α' hαV hα3 ?_
    intro q
    exact mem_homogeneousSections_of_eq (appTop_of'_comp (k := k) j α₀ prP prQt hα2 q)
      (mem_homogeneousSections_congr (hχ'j' q) (hMt2 (j q)))
  have hβmod : IsModHom G β' := by
    refine (isModHom_model_of_mem_homogeneousSections sB hV'aff
      (fun i : I => B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u i.1.down))
      (fun i : ULift.{u} (Fin r) => u i.down) θo (j.comp θ)
      (χ'.comp (AddSubmonoid.inclusion hSQ)) m) hM1 hM2 hM3 hMt1 hMt3 β' hβV' hβz ?_
    intro q
    exact mem_homogeneousSections_of_eq
      (appTop_of'_comp (k := k) (AddSubmonoid.inclusion hSQ) β₀ prP' prQt hβP' q)
      (hMt2 (AddSubmonoid.inclusion hSQ q))
  have hΘ' : ∀ x ∈ ΘJ, ∃ p : P, IsAddUnit p ∧ ιP p = x := fun x hx => by
    obtain ⟨w, hw⟩ := hΘ x hx
    exact ⟨w, w.isAddUnit, hw⟩
  obtain ⟨yt, hyt1, hyt2⟩ := exists_isFixed_lift_toroidalModel_addSubmonoid_sup sB V
    (fun i : ULift.{u} (Fin r) => u i.down) P ΘJ hn θ χ (ULift.{u} (Fin m)) hΘ' χ' hχ'j' hχ'T'
    h1 h2 h3 hMt1 hMt2 hMt3 α₀ hαV hα2 hα3 y hy
  have hb : (monoidToricBoundary k P).comap
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k j))) =
      (monoidToricBoundary k S).comap (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ)))) :=
    IsToricAddMonoid.comap_monoidToricBoundary_eq_of_bijOn k ΘJ hΘ n hNk S hbij hSQ
  have hbd : ((monoidToricBoundary k P).comap prP).comap α₀ =
      ((monoidToricBoundary k S).comap prP').comap β₀ :=
    comap_comap_eq_of_comp_eq (monoidToricBoundary k P) (monoidToricBoundary k S)
      α₀ β₀ prP prP' prQt _ _ hα2 hβP' hb
  exact ⟨Mt, instMt, yt, α', β', hyt1, hαet', hαmod, hβet, hβmod,
    Over.OverMorphism.ext hyt2, hαV.trans hβV'.symm, hbd⟩

end MMP
