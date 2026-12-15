module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality

/-!
# A basis of the logarithmic derivations over the affine opens of a toroidal chart

Let `W` be a log smooth scheme over `B` (`IsLogSmoothOver`), with boundary divisor `D_W` and
structure morphism `f : W ⟶ B`, where `B` lies over a field `k` of characteristic zero. Let `c` be
a toroidal chart (`ToroidalChartOverBase`): a base chart of `B`, given by an open `V` with
functions `u_1, …, u_r`, a toric monoid `Q` with `θ : ℕ^r → Q`, an integer `m`, and étale morphisms
`φ : U ⟶ W` and `ψ : U ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Give `U` the boundary `φ⁻¹(D_W)_red` and the
structure morphism `f ∘ φ`, and let `L = Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`. Write `z_j` (`1 ≤ j ≤ m`) for
the pullbacks along `ψ` of the coordinates of `𝔸^m` and `χ^q` (`q ∈ Q`) for the pullbacks along `ψ`
of the monomials of `𝔸_Q`. There are derivations `∂/∂z_j` and `δ_ℓ` (`ℓ ∈ L`) of `𝒪_U` relative to
`B` with `∂z_l/∂z_j = δ_{jl}`, `∂χ^q/∂z_j = 0`, `δ_ℓ(χ^q) = ℓ(q) χ^q` and `δ_ℓ(z_j) = 0`, such that
for every affine open `Spec A' ⊆ U` the `A'`-module `𝒟_{U/B}(Spec A')` of logarithmic derivations
is free of rank the relative logarithmic dimension `m + dim_k L` of `c`
(`ToroidalChartOverBase.relativeLogDimension`), with basis the restrictions to `Spec A'` of the
`∂/∂z_j` and of the `δ_ℓ` for `ℓ` in a basis of `L`.

## Main results

* `ToroidalChartOverBase.exists_basis_logDerivations`: there are derivations `∂/∂z_j` and `δ_ℓ` of
  `𝒪_U` relative to `B`, with `∂z_l/∂z_j = δ_{jl}`, `∂χ^q/∂z_j = 0`, `δ_ℓ(χ^q) = ℓ(q) χ^q` and
  `δ_ℓ(z_j) = 0`, whose restrictions to every affine open `Spec A' ⊆ U` form a basis of
  `𝒟_{U/B}(Spec A')` indexed by `Fin m ⊕ ι` for a basis `(ℓ_i)_{i ∈ ι}` of `L`, and `m + #ι` is the
  relative logarithmic dimension of `c`.

## Implementation notes

* The sections of `𝒟_{U/B}` over an affine open `Spec A' ⊆ U` are the `A'`-span of the derivations
  of `A' = Γ(U, Spec A')` induced on global sections, through
  `AlgebraicGeometry.Scheme.Opens.topIso`, by the logarithmic derivations (`IsLogDerivation`) of
  the open subscheme `Spec A'` with boundary the pullback of `φ⁻¹(D_W)_red` and structure map
  `f ∘ φ` restricted to `Spec A'`.
* The restriction of a derivation `D` of `𝒪_U` to `Spec A'` is its component
  `D(Spec A') : A' → A'`; the basis is required to act by these components.
* The derivations `∂/∂z_j` and `δ_ℓ` are pinned down by their values on the coordinates `z_j` and
  the monomials `χ^q`, which characterise a derivation relative to `B`.
* "Free of rank `n`" is recorded by the index type `Fin m ⊕ ι` of the basis, whose cardinality is
  `n`; over the empty affine open the module is zero and `Module.finrank` would be `0`.
* The boundary `φ⁻¹(D_W)_red` equals the scheme-theoretic preimage `φ⁻¹(D_W)`, since `D_W` is
  reduced and `φ` is étale; no affine open of the base is needed.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; characteristic zero is needed for
  `dim_k L = rank Qᵍᵖ - r`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

section Aux

open AffLocAux Helpers_lem_tzn1_mk_derivative_ideal_coherent

/-- The inverse image of a reduced closed subscheme under an étale (smooth) morphism is reduced,
so its radical is itself. -/
private theorem radical_comap_eq_self {X Y : Scheme.{u}} {DW : Y.IdealSheafData}
    (hred : IsReduced DW.subscheme) (g : X ⟶ Y) [Smooth g] :
    (DW.comap g).radical = DW.comap g := by
  obtain ⟨T, e⟩ : ∃ T, DW = Scheme.IdealSheafData.vanishingIdeal T :=
    ⟨_, Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW _ rfl⟩
  subst e
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g T
    ⟨g.base ⁻¹' (T : Set Y), T.isClosed.preimage g.continuous⟩ rfl]
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl

/-- The action of the restriction of a derivation to an open is the derivation. -/
private lemma act_restrict' {U S : Scheme.{u}} (U₁ : U.Opens) (g : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (R : Der g U₁)
    (hR : ∀ (Y : U.Opens) (a : Γ(U, Y)),
        R.d (X := op (U₁.ι ⁻¹ᵁ Y)) (U₁.ι.app Y a) = U₁.ι.app Y (D.d (X := op Y) a))
    (V : U.Opens) (hV : V ≤ U₁) (a : Γ(U, V)) :
    act R V hV a = D.d (X := op V) a := by
  apply app_injective U₁ V hV
  rw [app_act]
  exact hR V a

/-- The derivations `∂/∂z_j`, `δ_ℓ` restrict to a basis of the logarithmic derivations of the
boundary `φ⁻¹(D_W)` over an arbitrary affine open of `U`. -/
private theorem exists_basis_logSpan_of_radical {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w)
    (hrad : (DW.comap c.φ).radical = DW.comap c.φ)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k (ChartMain.GF c →+ k))
    (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (dℓ : ι → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hlz : ∀ j, IsLogDerivation (DW.comap c.φ) (dz j))
    (hlℓ : ∀ i, IsLogDerivation (DW.comap c.φ) (dℓ i))
    (h1 : ∀ j l, (dz j).d (X := op ⊤) (ChartMain.zF c l) = if j = l then (1 : Γ(c.U, ⊤)) else 0)
    (h2 : ∀ j q, (dz j).d (X := op ⊤) (ChartMain.chiF c q) = 0)
    (h3 : ∀ i q, (dℓ i).d (X := op ⊤) (ChartMain.chiF c q) =
      ChartMain.constF c (b i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) *
        ChartMain.chiF c q)
    (h4 : ∀ i j, (dℓ i).d (X := op ⊤) (ChartMain.zF c j) = 0)
    (A' : c.U.affineOpens) :
    ∃ bA : Module.Basis (Fin c.m ⊕ ι) Γ(c.U, A'.1)
        (logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) A'.1),
      (∀ j a, (bA (Sum.inl j) : Derivation ℤ Γ(c.U, A'.1) Γ(c.U, A'.1)) a =
        (dz j).d (X := op A'.1) a) ∧
      ∀ i a, (bA (Sum.inr i) : Derivation ℤ Γ(c.U, A'.1) Γ(c.U, A'.1)) a =
        (dℓ i).d (X := op A'.1) a := by
  haveI := c.etale_φ
  let U₁ : c.U.Opens := A'.1
  choose Rz hRz1 hRz2 using fun j : Fin c.m =>
    ChartMain.exists_restrict_app U₁ (c.φ ≫ f) (dz j)
  choose Rℓ hRℓ1 hRℓ2 using fun i : ι =>
    ChartMain.exists_restrict_app U₁ (c.φ ≫ f) (dℓ i)
  have hlogz : ∀ j, LogFD ((DW.comap c.φ).radical) (toFD (Rz j)) := by
    intro j X hX a ha
    show act (Rz j) X.1 hX a ∈ _
    rw [act_restrict' U₁ (c.φ ≫ f) (dz j) (Rz j) (hRz1 j) X.1 hX a]
    rw [hrad] at ha ⊢
    exact hlz j X a ha
  have hlogℓ : ∀ i, LogFD ((DW.comap c.φ).radical) (toFD (Rℓ i)) := by
    intro i X hX a ha
    show act (Rℓ i) X.1 hX a ∈ _
    rw [act_restrict' U₁ (c.φ ≫ f) (dℓ i) (Rℓ i) (hRℓ1 i) X.1 hX a]
    rw [hrad] at ha ⊢
    exact hlℓ i X a ha
  let Dz : Fin c.m → Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁) :=
    fun j => derOf (toFD (Rz j)) U₁ le_rfl
  let Dℓ : ι → Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁) :=
    fun i => derOf (toFD (Rℓ i)) U₁ le_rfl
  have hDz : ∀ j a, Dz j a = (dz j).d (X := op U₁) a := fun j a =>
    act_restrict' U₁ (c.φ ≫ f) (dz j) (Rz j) (hRz1 j) U₁ le_rfl a
  have hDℓ : ∀ i a, Dℓ i a = (dℓ i).d (X := op U₁) a := fun i a =>
    act_restrict' U₁ (c.φ ≫ f) (dℓ i) (Rℓ i) (hRℓ1 i) U₁ le_rfl a
  let v : Fin c.m ⊕ ι → logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) U₁ :=
    Sum.elim (fun j => ⟨Dz j, derOf_mem_logSpan (hlogz j)⟩)
      (fun i => ⟨Dℓ i, derOf_mem_logSpan (hlogℓ i)⟩)
  have hli : LinearIndependent Γ(c.U, U₁) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hs : ∀ s : Γ(c.U, U₁), ∑ j, g (Sum.inl j) • (dz j).d (X := op U₁) s +
        ∑ i, g (Sum.inr i) • (dℓ i).d (X := op U₁) s = 0 := by
      intro s
      have := congrArg (fun z : logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) U₁ =>
        (z : Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁)) s) hg
      simp only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum,
        Submodule.coe_smul] at this
      simp only [Derivation.add_apply, _root_.sum_apply, Derivation.smul_apply, v, Sum.elim_inl,
        Sum.elim_inr, hDz, hDℓ, Submodule.coe_zero, Derivation.zero_apply] at this
      exact this
    obtain ⟨ha, he⟩ := c.eq_zero_of_sum_smul_derivation_eq_zero (c.φ ≫ f) b b.linearIndependent
      dz dℓ h1 h2 h3 h4 U₁ (fun j => g (Sum.inl j)) (fun i => g (Sum.inr i)) hs
    intro i
    rcases i with j | i
    · exact congrFun ha j
    · exact congrFun he i
  have hsp : ⊤ ≤ Submodule.span Γ(c.U, U₁) (Set.range v) := by
    intro d _
    obtain ⟨δA, hlogA, hd⟩ := exists_FD_of_mem_logSpan d.2
    let δ : Der (c.φ ≫ f) U₁ := ofFD δA
    have hδ : IsLogDerivation (((DW.comap c.φ).radical).comap U₁.ι) δ :=
      isLog_ofFD _ δA hlogA
    have hδ' : IsLogDerivation (DW.comap (U₁.ι ≫ c.φ)) δ := by
      rw [Scheme.IdealSheafData.comap_comp, ← hrad]
      exact hδ
    have hhyp : ∀ V : U₁.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V,
        δ.d (X := op V.1) a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V :=
      fun V a ha => hδ' V a ha
    have gen := c.exists_derivation_eq_sum_coord_add_sum (ι := ι)
    dsimp only at gen
    obtain ⟨e, he⟩ := gen b dz dℓ h1 h2 h3 h4 U₁ δ hhyp
    obtain ⟨cz, hcz⟩ : ∃ cz : Fin c.m → Γ(U₁.toScheme, ⊤), ∀ s : Γ(U₁.toScheme, ⊤),
        dd δ ⊤ s = ∑ j, cz j * dd (Rz j) ⊤ s + ∑ i, e i * dd (Rℓ i) ⊤ s := by
      refine ⟨fun j => δ.d (X := op ⊤)
        (U₁.ι.appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))), fun s => ?_⟩
      have := he ⊤ s
      simp only [← hRz2, ← hRℓ2, ChartMain.map_refl] at this
      refine this.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (· * (dd (Rz j) ⊤ s)) (ChartMain.map_refl _)
    have hdexp : (d : Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁)) =
        ∑ j, (U₁.topIso.hom (cz j)) • Dz j + ∑ i, (U₁.topIso.hom (e i)) • Dℓ i := by
      ext a
      have h0 : d.1 a = U₁.topIso.hom (δ.d (X := op ⊤) (U₁.topIso.inv a)) := by
        rw [topIso_act, hd, act_ofFD]
      have h5 : δ.d (X := op ⊤) (U₁.topIso.inv a) =
          ∑ j, cz j * dd (Rz j) ⊤ (U₁.topIso.inv a) + ∑ i, e i * dd (Rℓ i) ⊤ (U₁.topIso.inv a) :=
        hcz _
      rw [h0, h5]
      simp only [map_add, map_sum, map_mul, Derivation.add_apply, _root_.sum_apply,
        Derivation.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact topIso_act U₁ (Rz j) a
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact topIso_act U₁ (Rℓ i) a
    have hd_eq : d = ∑ j, (U₁.topIso.hom (cz j)) • v (Sum.inl j) +
        ∑ i, (U₁.topIso.hom (e i)) • v (Sum.inr i) := by
      apply Subtype.ext
      rw [hdexp]
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, v, Sum.elim_inl,
        Sum.elim_inr]
    rw [hd_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl j, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
  refine ⟨Module.Basis.mk hli hsp, fun j a => ?_, fun i a => ?_⟩
  · rw [Module.Basis.mk_apply]
    exact hDz j a
  · rw [Module.Basis.mk_apply]
    exact hDℓ i a

end Aux

/-- **Logarithmic derivations of a toroidal chart over its affine opens.** Let `(W, D_W, f)` be
log smooth over a base over a field `k` of characteristic zero, `c` a toroidal chart, and give
`U` the boundary `φ⁻¹(D_W)_red` and structure map `f ∘ φ`. There are derivations `∂/∂z_j` and
`δ_ℓ` (`ℓ ∈ L = Hom(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`) of `𝒪_U` relative to `B`, characterised by
`∂z_l/∂z_j = δ_{jl}`, `∂χ^q/∂z_j = 0`, `δ_ℓ(χ^q) = ℓ(q) χ^q`, `δ_ℓ(z_j) = 0`, such that for every
basis `(ℓ_i)_{i ∈ ι}` of `L`, `m + #ι` is the relative logarithmic dimension of `c`, and on every
affine open `Spec A' ⊆ U` the restrictions of the `∂/∂z_j` and `δ_{ℓ_i}` form a basis of the
`A'`-module of logarithmic derivations. -/
@[mmp "lem_tzn1_al_chart_dimension_rank_chart_basis"]
public theorem ToroidalChartOverBase.exists_basis_logDerivations {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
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
      (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) ∧
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) ∧
      (∀ ℓ q, (dℓ ℓ).d (X := op ⊤) (χ q) = const (ev ℓ q) * χ q) ∧
      (∀ ℓ j, (dℓ ℓ).d (X := op ⊤) (z j) = 0) ∧
      ∀ {ι : Type*} [Fintype ι] (b : Module.Basis ι k (G →+ k)),
        Fintype.card (Fin c.m ⊕ ι) = c.relativeLogDimension ∧
        ∀ A' : c.U.affineOpens,
          ∃ bA : Module.Basis (Fin c.m ⊕ ι) Γ(c.U, A'.1)
              (Submodule.span Γ(c.U, A'.1)
                {d : Derivation ℤ Γ(c.U, A'.1) Γ(c.U, A'.1) |
                  ∃ δ : (PresheafOfModulesOfCommRing.unit A'.1.toScheme.presheaf).Derivation
                      (A'.1.ι ≫ (c.φ ≫ f)).c,
                    IsLogDerivation (((DW.comap c.φ).radical).comap A'.1.ι) δ ∧
                      ∀ a, d a = A'.1.topIso.hom (δ.d (X := op ⊤) (A'.1.topIso.inv a))}),
            (∀ j a, (bA (Sum.inl j) : Derivation ℤ Γ(c.U, A'.1) Γ(c.U, A'.1)) a =
              (dz j).d (X := op A'.1) a) ∧
            ∀ i a, (bA (Sum.inr i) : Derivation ℤ Γ(c.U, A'.1) Γ(c.U, A'.1)) a =
              (dℓ (b i)).d (X := op A'.1) a := by
  intro χ z const G ev
  haveI := c.etale_φ
  have hrad : (DW.comap c.φ).radical = DW.comap c.φ :=
    radical_comap_eq_self hW.isReduced c.φ
  obtain ⟨dz, dℓ, hlz, hlℓ, h1, h2, h3, h4⟩ := c.exists_coordDerivation_weightDerivation
  refine ⟨dz, dℓ, h1, h2, h3, h4, ?_⟩
  intro ι _ b
  refine ⟨?_, fun A' => ?_⟩
  · have hr := c.m_add_finrank_addMonoidHom_eq_relativeLogDimension k
    rw [Fintype.card_sum, Fintype.card_fin, ← Module.finrank_eq_card_basis b]
    exact hr
  · exact exists_basis_logSpan_of_radical c hrad b dz (fun i => dℓ (b i)) hlz
      (fun i => hlℓ (b i)) h1 h2 (fun i q => h3 (b i) q) (fun i j => h4 (b i) j) A'

end MMP
