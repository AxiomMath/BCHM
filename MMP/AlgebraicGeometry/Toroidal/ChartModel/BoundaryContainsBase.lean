module
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.BaseChart

/-!
# The boundary of the toroidal chart model contains the base boundary

Let `(V, u_1, …, u_r)` be a base chart of `(B, D_B)` (`IsBaseChart`), `Q` a commutative monoid with
a homomorphism `θ : ℕ^r → Q`, and `m ≥ 0`. In the model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal
chart (`ToroidalChartOverBase`), with projections `pr_V : M → V` and `M → 𝔸_Q`, the preimage
`pr_V⁻¹(D_B)` is contained in the boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`. Indeed
`D_B ∩ V = u⁻¹(∂𝔸^r)` as sets, and the torus of `𝔸_Q` is mapped into the torus of `𝔸^r` by
`𝔸_Q → 𝔸^r`, since each `χ^{θ(e_i)}` is a unit there.

## Main results

* `IsBaseChart.support_comap_suppIdeal_le_support_comap_monoidToricBoundary`:
  `pr_V⁻¹(D_B) ⊆ ∂M`.

## Implementation notes

* The model `M`, the projection `pr_V` (followed by `V.ι : V → B`) and the boundary `∂M`, the
  scheme-theoretic preimage of `∂𝔸_Q` (`monoidToricBoundary`) under `M → 𝔸_Q`, are written exactly
  as in the fields `ψ`, `pr_comp_ψ` and `comap_eq` of `ToroidalChartOverBase`. `pr_V⁻¹(D_B)` is the
  scheme-theoretic preimage of the reduced subscheme on `Supp D_B`
  (`Mori.DivisorWithCoeffs.suppIdeal`) under `pr_V`.
* The inclusion is one of supports, i.e. of underlying closed sets. It does not hold for
  closed subschemes, since `pr_V⁻¹(D_B)` need not be reduced (for `r = 1`, `Q = ℕ`, `θ(1) = 2`
  it is `V(t²)` while `∂M = V(t)`).
* The statement needs only the base chart; `Q` is an arbitrary commutative monoid and `θ` an
  arbitrary homomorphism, without the toricity, injectivity and non-unit conditions of a
  toroidal chart.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private lemma torus_image_mem {k : Type u} [CommRing k] {P Q ι : Type u} [AddCommMonoid P]
    [AddCommMonoid Q] [Fintype ι] (g : ι → P) (hg : AddSubmonoid.closure (Set.range g) = ⊤)
    (θ : P →+ Q) (z : Spec (CommRingCat.of (AddMonoidAlgebra k (Algebra.GrothendieckAddGroup Q)))) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))).base
      ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base z) ∈
      Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := P))))).base := by
  rw [(isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k g hg).2]
  generalize ∑ i, g i = q₀
  have hu : IsUnit ((AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))) ((AddMonoidAlgebra.mapDomainRingHom k θ)
        (AddMonoidAlgebra.of' k P q₀))) := by
    refine IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (-(Algebra.GrothendieckAddGroup.of (M := Q) (θ q₀))) 1) ?_
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single]
    rw [add_neg_cancel, AddMonoidAlgebra.one_def, mul_one]
  show (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k θ)
    (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))) z)) ∈
    (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k P q₀) :
      Set (PrimeSpectrum (AddMonoidAlgebra k P)))
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  intro h
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal h hu)

private lemma closure_single_eq_top (r : ℕ) :
    AddSubmonoid.closure (Set.range fun i : ULift.{u} (Fin r) => Finsupp.single i 1 :
      Set (ULift.{u} (Fin r) →₀ ℕ)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  clear * -
  induction f using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add a b f _ _ ih =>
    refine add_mem ?_ ih
    have : (Finsupp.single a b : ULift.{u} (Fin r) →₀ ℕ) = b • Finsupp.single a 1 := by
      simp
    rw [this]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self
      (f := fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ)) a)) b

private lemma support_comap_le {k : Type u} [Field k] {B V M : Scheme.{u}} (D : B.IdealSheafData)
    (ι : V ⟶ B) {r : ℕ} {Q : Type u} [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (F : V ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))
    (p₁ : M ⟶ V) (p₂ : M ⟶ Spec (.of (AddMonoidAlgebra k Q)))
    (hcomm : p₁ ≫ F = p₂ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    (hD : (monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).comap F = D.comap ι) :
    (D.comap (p₁ ≫ ι)).support ≤ ((monoidToricBoundary k Q).comap p₂).support := by
  intro x hx
  have h1 : ι.base (p₁.base x) ∈ D.support := by
    rwa [Scheme.IdealSheafData.support_comap] at hx
  have h2 : p₁.base x ∈ (D.comap ι).support := by
    rwa [Scheme.IdealSheafData.support_comap]
  rw [← hD, Scheme.IdealSheafData.support_comap] at h2
  have h3 : F.base (p₁.base x) ∈ (monoidToricBoundary k
      (ULift.{u} (Fin r) →₀ ℕ)).support := h2
  have hS : IsOpen (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := ULift.{u} (Fin r) →₀ ℕ))))).base) := by
    rw [(isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k _
      (closure_single_eq_top.{u} r)).2]
    exact (PrimeSpectrum.basicOpen _).isOpen
  have h4 : F.base (p₁.base x) ∈ closure (Set.range (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of
        (M := ULift.{u} (Fin r) →₀ ℕ))))).base)ᶜ := by
    have := Scheme.IdealSheafData.coe_support_vanishingIdeal (X := Spec (.of
      (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ⟨closure (Set.range (Spec.map
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := ULift.{u} (Fin r) →₀ ℕ))))).base)ᶜ,
          isClosed_closure⟩
    have h5 : F.base (p₁.base x) ∈ ((Scheme.IdealSheafData.vanishingIdeal ⟨closure
      (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := ULift.{u} (Fin r) →₀ ℕ))))).base)ᶜ,
          isClosed_closure⟩ : Scheme.IdealSheafData _).support : Set _) := h3
    rw [this] at h5
    exact h5
  rw [hS.isClosed_compl.closure_eq] at h4
  rw [Scheme.IdealSheafData.support_comap]
  show p₂.base x ∈ (monoidToricBoundary k Q).support
  have h6 : p₂.base x ∈ closure (Set.range (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    apply subset_closure
    rintro ⟨z, hz⟩
    apply h4
    have h7 := torus_image_mem (k := k) _ (closure_single_eq_top.{u} r) θ z
    rw [hz] at h7
    have : F.base (p₁.base x) = (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k θ))).base (p₂.base x) :=
      congrArg (fun f => f.base x) hcomm
    rw [this]
    exact h7
  have := Scheme.IdealSheafData.coe_support_vanishingIdeal (X := Spec (.of
      (AddMonoidAlgebra k Q))) ⟨closure (Set.range (Spec.map
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ, isClosed_closure⟩
  have h8 : p₂.base x ∈ ((Scheme.IdealSheafData.vanishingIdeal ⟨closure
      (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ,
          isClosed_closure⟩ : Scheme.IdealSheafData _).support : Set _) := by
    rw [this]; exact h6
  exact h8

/-- In the model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart over a base chart
`(V, u_1, …, u_r)`, the preimage `pr_V⁻¹(D_B)` of the base boundary is contained in the boundary
`∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`, as closed subsets of `M`. -/
@[mmp "lem_tzn1_model_boundary_contains_base"]
public theorem IsBaseChart.support_comap_suppIdeal_le_support_comap_monoidToricBoundary
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {b : B} {V : B.Opens} {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    {Q : Type u} [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    (DB.suppIdeal.comap ((𝔸(ULift.{u} (Fin m); pullback
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
        pullback.fst
          (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫
        V.ι)).support ≤
      ((monoidToricBoundary k Q).comap ((𝔸(ULift.{u} (Fin m); pullback
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd
            (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
                  Γ(V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))).support := by
  rw [← Category.assoc]
  exact support_comap_le DB.suppIdeal V.ι θ _ _ _
    (by rw [Category.assoc, Category.assoc, pullback.condition]) hV.comap_monoidToricBoundary

end MMP
