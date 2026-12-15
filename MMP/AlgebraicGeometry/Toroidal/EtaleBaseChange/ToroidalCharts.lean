module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.SncBaseNeighbourhood
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Morphisms.Flat.IsOpenMap
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.ChartAux

/-!
# Toroidal charts of an étale base change

Let `(W, D_W, f)` be a log smooth `B`-scheme over the SNC base `(B, D_B)`, `π : B₁ ⟶ B` an étale
morphism with `B₁` affine and connected, and `(W₁, D_{W₁}, f₁)`, with `g : W₁ ⟶ W`, the étale base
change of `(W, D_W, f)` along `π` (`IsEtaleBaseChange`). Let `w₁ ∈ W₁` and let
`(V, u, Q, θ, m, φ : U → W, ψ)` be a toroidal chart of `W` at `g(w₁)`. Then
`(π⁻¹V, u ∘ π, Q, θ, m, φ₁, ψ₁)` is a toroidal chart of `(W₁, D_{W₁}, f₁)` at `w₁` over
`(B₁, π⁻¹(D_B)_red)`, where `U₁ = U ×_B B₁`, `φ₁ = φ × id : U₁ → W ×_B B₁ = W₁` and
`ψ₁ = ψ ×_V id_{π⁻¹V} : U₁ → M ×_V π⁻¹V = π⁻¹V ×_{𝔸^r} 𝔸_Q × 𝔸^m`.

## Main results

* `ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange`: the base change of a toroidal chart
  along an étale base change is a toroidal chart.

## Implementation notes

* The new chart is a term `c₁` of `ToroidalChartOverBase` for the base `B₁` with structure morphism
  `π ≫ s_B` and divisor `Mori.preimageDivisor π D_B.supp`. Its data are identified with the
  base-changed data as follows: `c₁.V = π⁻¹(V)`; `c₁.r = r` and `c₁.u_i` is the pullback `π^* u_i`;
  an isomorphism `ι : Q ≃+ c₁.Q` with `ι(θ(e_i)) = c₁.θ(e_i)`; `c₁.m = m`; an isomorphism
  `c₁.U ≅ U ×_B B₁` under which `φ₁` has components `φ ∘ pr_U` and `pr_{B₁}`.
* The morphism `ψ₁` to `M₁ = π⁻¹V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is determined by its components: its
  `π⁻¹V`-component is `f₁ ∘ φ₁` (the field `pr_comp_ψ` of the chart), and `ψ₁ = ψ ×_V id` says that
  the pullback along `ψ₁` of every monomial `χ^{ι(q)}` on `𝔸_Q` and of every coordinate `z_j` of
  `𝔸^m` is the pullback along `ψ ∘ pr_U` of `χ^q`, respectively `z_j`. These are the last two
  conditions of `exists_chart_of_isEtaleBaseChange`; `χ^q` is
  `AddMonoidAlgebra.of' k Q q ∈ k[Q] = Γ(𝔸_Q)` and `z_j` is `AlgebraicGeometry.AffineSpace.coord`.
* Of the hypotheses on `(W, D_W, f)` and `π`, only those the conclusion uses are assumed: the
  boundary `D_W` is reduced (part of `IsLogSmoothOver`), `π` is étale and `B₁` is affine, so that
  `π⁻¹(Supp D_B)` has finitely many irreducible components; connectedness of `B₁` is not needed for
  the charts.
* The base chart `(π⁻¹V, π^* u)` is a base chart of `(B₁, π⁻¹(D_B)_red)`: the morphism `π⁻¹V → 𝔸^r`
  is the composite of the étale restriction `π⁻¹V → V` with `u`, and every irreducible component of
  `π⁻¹(Supp D_B)` is a prime divisor, so that the reduced preimage `π⁻¹(D_B)_red` has support
  `π⁻¹(Supp D_B)`.
* The equality of boundaries `φ₁⁻¹(D_{W₁}) = ψ₁⁻¹(∂M₁)` is deduced from the one for the chart of
  `W` by pulling back along `pr_U`, and by the fact that the preimage under a smooth morphism of
  the radical of an ideal sheaf is the preimage of the reduced closed subscheme on its support; in
  particular the reducedness of `D_W` is not used.
* Abramovich and Karu work over `ℂ`; here the base field is an arbitrary field `k`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP

/-- A morphism that is smooth at every point is smooth. -/
private theorem smooth_of_isSmoothScheme_aux {X S : Scheme.{u}} {f : X ⟶ S}
    (h : Mori.IsSmoothScheme f) : Smooth f := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} => U.1) ?_ fun U => U.2
  rw [← h, Mori.smoothLocus, sSup_eq_iSup']
  rfl

/-- A closed subset of a Noetherian space has finitely many maximal irreducible subsets, and they
cover it. -/
theorem finite_and_cover_maximal_irreducible_subsets {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {Z' : Set X} (hZ'c : IsClosed Z') :
    {T : Set X | Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T}.Finite ∧
      ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
        y ∈ T := by
  classical
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
      y ∈ T := by
    intro y hy
    have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
    have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
    obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
    refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
    rintro T' ⟨hT'i, hT'Z⟩ htT'
    obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
    have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
    exact hT't'.trans this
  exact ⟨hSfin.subset hmaxS, hcover⟩

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq_aux {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((Mori.preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨hSfin, hcover⟩ := finite_and_cover_maximal_irreducible_subsets hZ'c
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun _ hE => hE) hinj hSfin
  have hD : Mori.preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (Mori.preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := closure_subset_iff_isClosed.mp
      (hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure)
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X)
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
    have hsupp : (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support = T := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, hsupp ▸ hyT⟩
    rw [hcoeff]
    show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
    rw [hsupp]
    exact hT

/-- A maximal irreducible subset of `π⁻¹(Z)` of the form `closure {ι ξ'}`, with `ι : W ⟶ B₁` the
inclusion of an open, restricts to a maximal irreducible subset of the preimage of `Z` in `W`. -/
theorem maximal_closure_restrict_opens {B B₁ : Scheme.{u}} (π : B₁ ⟶ B) {Z : Set B}
    (hZ : IsClosed Z) (W : B₁.Opens) (ξ' : W.toScheme)
    (hT : Maximal (fun S : Set B₁ => IsIrreducible S ∧ S ⊆ π.base ⁻¹' Z)
      (closure {W.ι.base ξ'})) :
    Maximal (fun S : Set W.toScheme => IsIrreducible S ∧ S ⊆ (W.ι ≫ π).base ⁻¹' Z)
      (closure {ξ'}) := by
  have hcl : closure ({ξ'} : Set W.toScheme) = W.ι.base ⁻¹' closure {W.ι.base ξ'} := by
    rw [W.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    rw [Set.image_singleton]
  rw [hcl]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨⟨ξ', subset_closure rfl⟩, hT.1.1.2.preimage W.ι.isOpenEmbedding⟩
  · intro x hx
    exact hT.1.2 hx
  · intro S ⟨hSirr, hSsub⟩ hle
    have hξS : W.ι.base ξ' ∈ W.ι.base '' S := ⟨ξ', hle (subset_closure rfl), rfl⟩
    have hS'irr : IsIrreducible (closure (W.ι.base '' S)) :=
      (hSirr.image _ W.ι.continuous.continuousOn).closure
    have hS'sub : closure (W.ι.base '' S) ⊆ π.base ⁻¹' Z := by
      refine closure_minimal ?_ (hZ.preimage π.continuous)
      rintro _ ⟨x, hx, rfl⟩
      exact hSsub hx
    have h1 : closure {W.ι.base ξ'} ⊆ closure (W.ι.base '' S) :=
      closure_mono (Set.singleton_subset_iff.2 hξS)
    have h2 := hT.2 ⟨hS'irr, hS'sub⟩ h1
    intro x hx
    exact h2 (subset_closure ⟨x, hx, rfl⟩)

/-- The generic point of a component of the preimage of the boundary under an étale morphism has
height one. -/
private theorem coheight_eq_one_of_maximal {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCPair sB DB)
    (π : B₁ ⟶ B) [Etale π] (ξ : B₁)
    (hT : Maximal (fun S : Set B₁ => IsIrreducible S ∧ S ⊆ π.base ⁻¹' (DB.supp : Set B))
      (closure {ξ})) :
    Order.coheight ξ = 1 := by
  haveI : Smooth sB := smooth_of_isSmoothScheme_aux hB.isSmoothScheme
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed k
  haveI : IsNormal B := isNormal_of_smooth sB
  haveI : Smooth (π ≫ sB) := inferInstance
  haveI : IsNormal B₁ := isNormal_of_etale π
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sB)
  haveI : IsIntegral B := hB.isVariety.toIsIntegral
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := B₁)
  set W : B₁.Opens := U (ConnectedComponents.mk ξ) with hW
  have hξW : ξ ∈ W := by rw [← SetLike.mem_coe, hU]; rfl
  haveI : IsIntegral W.toScheme := (hUi _).1
  haveI : IsLocallyNoetherian W.toScheme := inferInstance
  haveI : IsDominant (W.ι ≫ π) := by
    haveI : Etale (W.ι ≫ π) := inferInstance
    have hopen : IsOpenMap (W.ι ≫ π).base := Scheme.Hom.isOpenMap_of_flat _
    refine ⟨?_⟩
    have hne : (Set.range (W.ι ≫ π).base).Nonempty := ⟨_, ⟨⟨ξ, hξW⟩, rfl⟩⟩
    have := hopen.isOpen_range.dense hne
    exact this
  set ξ' : W.toScheme := ⟨ξ, hξW⟩ with hξ'
  have hmax := maximal_closure_restrict_opens π DB.supp.isClosed W ξ' hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal (W.ι ≫ π) hmax
  have hEgen : E.genericPoint = ξ' := by
    apply (inseparable_iff_closure_eq.mpr _).eq
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure, hE]
  have h1 : Order.coheight ξ' = 1 := by
    rw [← hEgen]; exact E.coheight_genericPoint
  have h2 := ringKrullDim_stalk_eq_coheight ξ'
  have h3 := ringKrullDim_stalk_eq_coheight ξ
  haveI : IsIso (W.ι.stalkMap ξ') := IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι ξ'
  have e : ringKrullDim (B₁.presheaf.stalk (W.ι ξ')) =
      ringKrullDim (W.toScheme.presheaf.stalk ξ') :=
    ringKrullDim_eq_of_ringEquiv (CategoryTheory.Iso.commRingCatIsoToRingEquiv
      (asIso (W.ι.stalkMap ξ')))
  rw [h1] at h2
  have h3' : ringKrullDim (B₁.presheaf.stalk (W.ι ξ')) = ((Order.coheight ξ : ℕ∞) : WithBot ℕ∞) :=
    h3
  rw [e, h2] at h3'
  exact_mod_cast h3'.symm

/-- **The support of `π⁻¹(D_B)_red`.** For an étale morphism `π : B₁ ⟶ B` with `B₁` affine and an
snc pair `(B, D_B)`, the divisorial part `π⁻¹(D_B)_red` of `π⁻¹(Supp D_B)` has support
`π⁻¹(Supp D_B)`: every irreducible component of `π⁻¹(Supp D_B)` is a prime divisor. -/
private theorem supp_preimageDivisor_of_etale {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCPair sB DB)
    (π : B₁ ⟶ B) [Etale π] [IsAffine B₁] :
    ((Mori.preimageDivisor π DB.supp).supp : Set B₁) = π.base ⁻¹' (DB.supp : Set B) := by
  haveI : Smooth sB := smooth_of_isSmoothScheme_aux hB.isSmoothScheme
  haveI : Smooth (π ≫ sB) := inferInstance
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian B₁ := ⟨⟩
  haveI : NoetherianSpace B₁ := inferInstance
  refine supp_preimageDivisor_eq_aux π DB.supp ?_
  intro T hT
  set e := irreducibleSetEquivPoints (α := B₁)
  have hTE : T = e.symm (e T) := (e.symm_apply_apply T).symm
  have hcl : (T : Set B₁) = closure {e T} := by
    have : ((e.symm (e T) : IrreducibleCloseds B₁) : Set B₁) = T := by rw [← hTE]
    rw [← this]; rfl
  rw [hTE, Order.coheight_orderIso]
  refine coheight_eq_one_of_maximal hB π (e T) ?_
  rw [← hcl]
  exact hT

/-- The morphism `u = (u_1, …, u_r) : V ⟶ 𝔸^r`. -/
private noncomputable abbrev uMap (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

private theorem appTop_morphismRestrict_topIso_inv {B B₁ : Scheme.{u}} (π : B₁ ⟶ B)
    (V : B.Opens) (x : Γ(B, V)) :
    (π ∣_ V).appTop (V.topIso.inv x) = (π ⁻¹ᵁ V).topIso.inv (π.app V x) := by
  rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
  have h := π.naturality (eqToHom (show V.ι ''ᵁ ⊤ = V by simp)).op
  have h2 := ConcreteCategory.congr_hom h x
  change (B₁.presheaf.map (eqToHom _).op).hom ((π.app (V.ι ''ᵁ ⊤)).hom
    ((B.presheaf.map (eqToHom _).op).hom x)) = _
  have h3 : (π.app (V.ι ''ᵁ ⊤)).hom
    ((B.presheaf.map (eqToHom (show V.ι ''ᵁ ⊤ = V by simp)).op).hom x) = _ := h2
  rw [h3]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

private theorem uMap_preimage {k : Type u} [Field k] {B B₁ : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (π : B₁ ⟶ B) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    uMap k (π ≫ sB) (π ⁻¹ᵁ V) (fun i => π.app V (u i)) = (π ∣_ V) ≫ uMap k sB V u := by
  unfold uMap
  rw [← Category.assoc (π ∣_ V), Scheme.toSpecΓ_naturality, Category.assoc]
  erw [← Spec.map_comp]
  congr 2
  have htop : Scheme.Hom.appTop ((π ⁻¹ᵁ V).ι ≫ π ≫ sB) =
      Scheme.Hom.appTop (V.ι ≫ sB) ≫ Scheme.Hom.appTop (π ∣_ V) := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, Scheme.Hom.comp_appTop]
  refine CommRingCat.hom_ext ?_
  show _ = ((Scheme.Hom.appTop (π ∣_ V)).hom.comp (MvPolynomial.eval₂Hom _ _))
  rw [MvPolynomial.comp_eval₂Hom, CommRingCat.hom_ofHom]
  congr 1
  · rw [htop]; rfl
  · funext i
    exact (appTop_morphismRestrict_topIso_inv π V (u i.down)).symm

/-- A base chart at `π b₁` pulls back along an étale morphism `π` to a base chart at `b₁` of
`(B₁, π⁻¹(D_B)_red)`. -/
private theorem isBaseChart_preimage {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCPair sB DB)
    (π : B₁ ⟶ B) [Etale π] [IsAffine B₁] (b₁ : B₁) {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB (π.base b₁) V u) :
    IsBaseChart (π ≫ sB) (Mori.preimageDivisor π DB.supp) b₁ (π ⁻¹ᵁ V)
      (fun i => π.app V (u i)) := by
  have hsm := hV.smooth
  refine ⟨hV.mem, ?_, ?_⟩
  · show Smooth (uMap k (π ≫ sB) (π ⁻¹ᵁ V) (fun i => π.app V (u i)))
    rw [uMap_preimage]
    haveI : Smooth (uMap k sB V u) := hsm
    haveI : Etale (π ∣_ V) := inferInstance
    infer_instance
  · show (monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).comap
      (uMap k (π ≫ sB) (π ⁻¹ᵁ V) (fun i => π.app V (u i))) = _
    rw [uMap_preimage, Scheme.IdealSheafData.comap_comp]
    have h := hV.comap_monoidToricBoundary
    rw [h, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
      Scheme.IdealSheafData.comap_comp]
    congr 1
    haveI : Smooth π := inferInstance
    rw [Mori.DivisorWithCoeffs.suppIdeal, Mori.DivisorWithCoeffs.suppIdeal]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth π DB.supp _
      (supp_preimageDivisor_of_etale hB π)

/-- Points of a pullback: if `f x = g y`, some point of the pullback lies over `x` and `y`. -/
private theorem exists_preimage_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y)
    (hxy : f.base x = g.base y) : ∃ z : P, fst.base z = x ∧ snd.base z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hxy
  refine ⟨h.isoPullback.inv.base z, ?_, ?_⟩
  · have := congrArg (fun φ => φ.base z) h.isoPullback_inv_fst
    exact this.trans hz1
  · have := congrArg (fun φ => φ.base z) h.isoPullback_inv_snd
    exact this.trans hz2

/-- The pullback of a pullback square along an open subscheme: if `S = aU ≫ V.ι` factors through
`V`, then `U₁ = U ×_V π⁻¹V`. -/
private theorem exists_isPullback_restrict {B B₁ U U₁ : Scheme.{u}} (π : B₁ ⟶ B) (V : B.Opens)
    (S : U ⟶ B) (p₁ : U₁ ⟶ U) (p₂ : U₁ ⟶ B₁) (hS : IsPullback p₁ p₂ S π)
    (aU : U ⟶ V.toScheme) (haU : aU ≫ V.ι = S) :
    ∃ b : U₁ ⟶ (π ⁻¹ᵁ V).toScheme, b ≫ (π ⁻¹ᵁ V).ι = p₂ ∧ IsPullback p₁ b aU (π ∣_ V) := by
  have hPb := isPullback_morphismRestrict π V
  have hw : (p₁ ≫ aU) ≫ V.ι = p₂ ≫ π := by rw [Category.assoc, haU]; exact hS.w
  refine ⟨hPb.lift (p₁ ≫ aU) p₂ hw, hPb.lift_snd _ _ _, ?_⟩
  refine IsPullback.of_bot (v₂₁ := (π ⁻¹ᵁ V).ι) (v₂₂ := V.ι) ?_ ?_ hPb
  · rw [hPb.lift_snd, haU]; exact hS
  · exact hPb.lift_fst _ _ _ |>.symm

/-- The square of fibre products over a morphism: if `N₁ = V₁ ×_A S` and `N = V ×_A S` with
`V₁ → A` factoring through `pV : V₁ → V`, then `N₁ = N ×_V V₁`. -/
private theorem isPullback_pullback_lift {V₁ V A S : Scheme.{u}} (pV : V₁ ⟶ V) (u : V ⟶ A)
    (u₁ : V₁ ⟶ A) (hu : u₁ = pV ≫ u) (q : S ⟶ A) :
    IsPullback (pullback.lift (pullback.fst u₁ q ≫ pV) (pullback.snd u₁ q)
        (by rw [Category.assoc, ← hu]; exact pullback.condition))
      (pullback.fst u₁ q) (pullback.fst u q) pV := by
  subst hu
  refine IsPullback.of_right (h₁₂ := pullback.snd u q) (h₂₂ := u) ?_ ?_
    (IsPullback.of_hasPullback u q).flip
  · simpa using (IsPullback.of_hasPullback (pV ≫ u) q).flip
  · simp

/-- Lifting a pullback square to fibre products: if `U₁ = U ×_V V₁`, then `U₁` is the pullback of
`U ⟶ V ×_A S` along `V₁ ×_A S ⟶ V ×_A S`. -/
private theorem exists_isPullback_pullback_lift {V₁ V A S U U₁ : Scheme.{u}} (pV : V₁ ⟶ V)
    (u : V ⟶ A) (u₁ : V₁ ⟶ A) (hu : u₁ = pV ≫ u) (q : S ⟶ A) (P : U ⟶ pullback u q)
    (p₁ : U₁ ⟶ U) (b : U₁ ⟶ V₁) (hb : IsPullback p₁ b (P ≫ pullback.fst u q) pV) :
    ∃ ρ : U₁ ⟶ pullback u₁ q, ρ ≫ pullback.fst u₁ q = b ∧
      ρ ≫ pullback.snd u₁ q = p₁ ≫ P ≫ pullback.snd u q ∧
      IsPullback p₁ ρ P (pullback.lift (pullback.fst u₁ q ≫ pV) (pullback.snd u₁ q)
        (by rw [Category.assoc, ← hu]; exact pullback.condition)) := by
  let qN : pullback u₁ q ⟶ pullback u q :=
    pullback.lift (pullback.fst u₁ q ≫ pV) (pullback.snd u₁ q)
      (by rw [Category.assoc, ← hu]; exact pullback.condition)
  have hN : IsPullback qN (pullback.fst u₁ q) (pullback.fst u q) pV :=
    isPullback_pullback_lift pV u u₁ hu q
  have hρcond : b ≫ u₁ = (p₁ ≫ P ≫ pullback.snd u q) ≫ q := by
    rw [hu, ← Category.assoc b, ← hb.w]
    simp only [Category.assoc, pullback.condition]
  let ρ : U₁ ⟶ pullback u₁ q := pullback.lift b (p₁ ≫ P ≫ pullback.snd u q) hρcond
  have hρ1 : ρ ≫ pullback.fst u₁ q = b := pullback.lift_fst _ _ _
  have hρ2 : ρ ≫ pullback.snd u₁ q = p₁ ≫ P ≫ pullback.snd u q := pullback.lift_snd _ _ _
  refine ⟨ρ, hρ1, hρ2, ?_⟩
  change IsPullback p₁ ρ P qN
  refine IsPullback.of_bot (v₂₁ := pullback.fst u₁ q) (v₂₂ := pullback.fst u q) ?_ ?_ hN
  · rw [hρ1]; exact hb
  · have hqN1 : qN ≫ pullback.fst u q = pullback.fst u₁ q ≫ pV := pullback.lift_fst _ _ _
    have hqN2 : qN ≫ pullback.snd u q = pullback.snd u₁ q := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · have e1 : (p₁ ≫ P) ≫ pullback.fst u q = p₁ ≫ P ≫ pullback.fst u q := Category.assoc _ _ _
      have e2 : (ρ ≫ qN) ≫ pullback.fst u q = b ≫ pV := by
        rw [Category.assoc, hqN1, ← Category.assoc, hρ1]
      rw [e1, e2]; exact hb.w
    · have e1 : (p₁ ≫ P) ≫ pullback.snd u q = p₁ ≫ P ≫ pullback.snd u q :=
        Category.assoc _ _ _
      have e2 : (ρ ≫ qN) ≫ pullback.snd u q = p₁ ≫ P ≫ pullback.snd u q := by
        rw [Category.assoc, hqN2, hρ2]
      rw [e1, e2]

/-- The base change of an étale morphism to an affine space `𝔸^n_N`: if `U₁ = U ×_N N₁`, then
`ψ₁ : U₁ ⟶ 𝔸^n_{N₁}` with the same coordinates is étale. -/
private theorem exists_etale_lift {n : Type u} {U U₁ N N₁ : Scheme.{u}} (qN : N₁ ⟶ N)
    (ψ : U ⟶ 𝔸(n; N)) [Etale ψ] (p₁ : U₁ ⟶ U) (ρ : U₁ ⟶ N₁)
    (hρ : IsPullback p₁ ρ (ψ ≫ (𝔸(n; N) ↘ N)) qN) :
    ∃ ψ₁ : U₁ ⟶ 𝔸(n; N₁), ψ₁ ≫ (𝔸(n; N₁) ↘ N₁) = ρ ∧
      (∀ i, ψ₁.appTop (AffineSpace.coord N₁ i) = p₁.appTop (ψ.appTop (AffineSpace.coord N i))) ∧
      Etale ψ₁ := by
  set ψ₁ : U₁ ⟶ 𝔸(n; N₁) :=
    AffineSpace.homOfVector ρ (fun i => (p₁ ≫ ψ).appTop (AffineSpace.coord N i)) with hψ₁
  have hover : ψ₁ ≫ (𝔸(n; N₁) ↘ N₁) = ρ := AffineSpace.homOfVector_over _ _
  have hcoord : ∀ i, ψ₁.appTop (AffineSpace.coord N₁ i) =
      (p₁ ≫ ψ).appTop (AffineSpace.coord N i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ _
  have hcomm : ψ₁ ≫ AffineSpace.map n qN = p₁ ≫ ψ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hover, Category.assoc]
      exact hρ.w.symm
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord, hcoord]
  have hP : IsPullback p₁ ψ₁ ψ (AffineSpace.map n qN) :=
    IsPullback.of_bot (v₂₁ := (𝔸(n; N₁) ↘ N₁)) (v₂₂ := (𝔸(n; N) ↘ N))
      (by rw [hover]; exact hρ) hcomm.symm (AffineSpace.isPullback_map (n := n) qN)
  exact ⟨ψ₁, hover, hcoord, MorphismProperty.of_isPullback (P := @Etale) hP inferInstance⟩

/-- Maps into a pullback. -/
private theorem exists_lift_aux {P X Y Z U₁ : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (a : U₁ ⟶ X) (b : U₁ ⟶ Y)
    (hab : a ≫ f = b ≫ g) : ∃ φ : U₁ ⟶ P, φ ≫ fst = a ∧ φ ≫ snd = b :=
  ⟨h.lift a b hab, h.lift_fst a b hab, h.lift_snd a b hab⟩

/-- **Charts of an étale base change.** Let `(W₁, D_{W₁}, f₁)`, with `g : W₁ ⟶ W`, be the étale
base change of the log smooth `B`-scheme `(W, D_W, f)` along `π : B₁ ⟶ B`. A toroidal chart
`c = (V, u, Q, θ, m, φ, ψ)` of `W` at `g(w₁)` yields a toroidal chart `c₁` of `W₁` at `w₁` over
`(B₁, π⁻¹(D_B)_red)` with `c₁.V = π⁻¹V`, `c₁.u = π^* u`, `(c₁.Q, c₁.θ) ≅ (Q, θ)`, `c₁.m = m`,
`c₁.U ≅ U ×_B B₁`, `φ₁ = φ × id` and `ψ₁ = ψ ×_V id_{π⁻¹V}`. -/
@[mmp "lem_tzn1_or_etale_base"]
public theorem ToroidalChartOverBase.exists_chart_of_isEtaleBaseChange {k : Type u} [Field k]
    {B W B₁ W₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {π : B₁ ⟶ B} {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁}
    {DW₁ : W₁.IdealSheafData} (hB : IsSNCBase sB DB) (hDW : IsReduced DW.subscheme)
    [Etale π] [IsAffine B₁] (h : IsEtaleBaseChange f DW π g f₁ DW₁)
    (w₁ : W₁) (c : ToroidalChartOverBase sB DB f DW (g.base w₁)) :
    ∃ (c₁ : ToroidalChartOverBase (π ≫ sB) (Mori.preimageDivisor π DB.supp) f₁ DW₁ w₁)
      (hV : c₁.V = π ⁻¹ᵁ c.V) (hr : c₁.r = c.r) (ι : c.Q ≃+ c₁.Q) (hm : c₁.m = c.m)
      (eU : c₁.U ≅ pullback (c.φ ≫ f) π),
      (∀ i : Fin c.r, c₁.u (Fin.cast hr.symm i) =
        B₁.presheaf.map (homOfLE hV.le).op (π.app c.V (c.u i))) ∧
      (∀ i : Fin c.r, ι (c.θ (Finsupp.single ⟨i⟩ 1)) =
        c₁.θ (Finsupp.single ⟨Fin.cast hr.symm i⟩ 1)) ∧
      c₁.φ ≫ g = eU.hom ≫ pullback.fst (c.φ ≫ f) π ≫ c.φ ∧
      c₁.φ ≫ f₁ = eU.hom ≫ pullback.snd (c.φ ≫ f) π ∧
      (∀ q : c.Q,
        (eU.hom ≫ pullback.fst (c.φ ≫ f) π ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
            pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) =
        (c₁.ψ ≫ (𝔸(ULift.{u} (Fin c₁.m); _) ↘ _) ≫ pullback.snd
            (c₁.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom
                ((Scheme.ΓSpecIso (.of k)).inv ≫ (c₁.V.ι ≫ π ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c₁.r) ↦ c₁.V.topIso.inv (c₁.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₁.r) →₀ ℕ)) ⟶
                  Γ(c₁.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₁.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₁.Q))).inv
            (AddMonoidAlgebra.of' k c₁.Q (ι q)))) ∧
      ∀ j : Fin c.m, (eU.hom ≫ pullback.fst (c.φ ≫ f) π).appTop
          (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) =
        c₁.ψ.appTop (AffineSpace.coord _ ⟨Fin.cast hm.symm j⟩) := by
  classical
  have hDW₁ := h.boundary_eq
  subst hDW₁
  have hsq : IsPullback g f₁ f π := h.isPullback
  have hpt : f.base (g.base w₁) = π.base (f₁.base w₁) :=
    congrArg (fun φ => φ.base w₁) hsq.w
  have hbc : IsBaseChart (π ≫ sB) (Mori.preimageDivisor π DB.supp) (f₁.base w₁) (π ⁻¹ᵁ c.V)
      (fun i => π.app c.V (c.u i)) := by
    refine isBaseChart_preimage hB.toIsSNCPair π (f₁.base w₁) ?_
    rw [← hpt]; exact c.isBaseChart
  haveI : Etale c.φ := c.etale_φ
  haveI : Etale c.ψ := c.etale_ψ
  have hkey : ∃ (U₁ : Scheme.{u}) (p₁ : U₁ ⟶ c.U) (p₂ : U₁ ⟶ B₁),
      IsPullback p₁ p₂ (c.φ ≫ f) π :=
    ⟨pullback (c.φ ≫ f) π, pullback.fst (c.φ ≫ f) π, pullback.snd (c.φ ≫ f) π,
      IsPullback.of_hasPullback (c.φ ≫ f) π⟩
  obtain ⟨U₁, p₁, p₂, hS_pb⟩ := hkey
  have hcond : (p₁ ≫ c.φ) ≫ f = p₂ ≫ π := by rw [Category.assoc]; exact hS_pb.w
  have hex := exists_lift_aux (U₁ := U₁) hsq (p₁ ≫ c.φ) p₂ hcond
  obtain ⟨φ₁, hφ₁⟩ := hex
  have hφ₁g : φ₁ ≫ g = p₁ ≫ c.φ := hφ₁.1
  have hφ₁f : φ₁ ≫ f₁ = p₂ := hφ₁.2
  have hL : IsPullback p₁ φ₁ c.φ g :=
    IsPullback.of_bot (v₂₁ := f₁) (v₂₂ := f) (by rw [hφ₁f]; exact hS_pb) hφ₁g.symm hsq
  haveI : Etale φ₁ := MorphismProperty.of_isPullback (P := @Etale) hL inferInstance
  have hrange : w₁ ∈ Set.range φ₁.base := by
    obtain ⟨x, hx⟩ := c.mem_range
    obtain ⟨z, -, hz⟩ := exists_preimage_of_isPullback hL x w₁ hx
    exact ⟨z, hz⟩
  have hrange2 : Set.range (φ₁ ≫ f₁).base ⊆ ((π ⁻¹ᵁ c.V : B₁.Opens) : Set B₁) := by
    rintro _ ⟨z, rfl⟩
    have hw := congrArg (fun φ => φ.base z) hS_pb.w
    have h1 := c.range_subset ⟨p₁.base z, rfl⟩
    rw [hφ₁f]
    show π.base (p₂.base z) ∈ (c.V : Set B)
    rw [← show (p₂ ≫ π).base z = π.base (p₂.base z) from rfl, ← hw]
    exact h1
  let q₀ := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
  let uV := uMap k sB c.V c.u
  let u₁f : Fin c.r → Γ(B₁, π ⁻¹ᵁ c.V) := fun i => π.app c.V (c.u i)
  let uV₁ := uMap k (π ≫ sB) (π ⁻¹ᵁ c.V) u₁f
  have hK : uV₁ = (π ∣_ c.V) ≫ uV := uMap_preimage sB π c.V c.u
  let P : c.U ⟶ pullback uV q₀ := c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)
  let aU : c.U ⟶ c.V.toScheme := P ≫ pullback.fst uV q₀
  have haU : aU ≫ c.V.ι = c.φ ≫ f := by
    rw [← c.pr_comp_ψ]
    simp only [aU, P, Category.assoc]
    rfl
  have hb := exists_isPullback_restrict π c.V (c.φ ≫ f) p₁ p₂ hS_pb aU haU
  obtain ⟨b, hb'⟩ := hb
  have hb1 : b ≫ (π ⁻¹ᵁ c.V).ι = p₂ := hb'.1
  have hb2 : IsPullback p₁ b aU (π ∣_ c.V) := hb'.2
  have hb2' : IsPullback p₁ b (P ≫ pullback.fst uV q₀) (π ∣_ c.V) := hb2
  have hρ := exists_isPullback_pullback_lift (π ∣_ c.V) uV uV₁ hK q₀ P p₁ b hb2'
  obtain ⟨ρ, hρ1, hρ2, hρpb⟩ := hρ
  have hψ₁ := exists_etale_lift _ c.ψ p₁ ρ hρpb
  obtain ⟨ψ₁, hψ₁'⟩ := hψ₁
  have hψ₁1 : ψ₁ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) = ρ := hψ₁'.1
  have hψ₁2 : ∀ i, ψ₁.appTop (AffineSpace.coord (pullback uV₁ q₀) i) =
      p₁.appTop (c.ψ.appTop (AffineSpace.coord (pullback uV q₀) i)) := hψ₁'.2.1
  have hψ₁3 : Etale ψ₁ := hψ₁'.2.2
  have hpr : ψ₁ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst uV₁ q₀ ≫
      (π ⁻¹ᵁ c.V).ι = φ₁ ≫ f₁ := by
    rw [← Category.assoc ψ₁, hψ₁1, ← Category.assoc ρ, hρ1, hb1, hφ₁f]
  have hmono : ψ₁ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV₁ q₀ =
      p₁ ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV q₀ := by
    rw [← Category.assoc ψ₁, hψ₁1, hρ2]
    rfl
  have hTb : ∃ Tb : TopologicalSpace.Closeds (Spec (CommRingCat.of (AddMonoidAlgebra k c.Q))),
      monoidToricBoundary k c.Q = Scheme.IdealSheafData.vanishingIdeal Tb := ⟨_, rfl⟩
  have hcomap : (DW.comap g).radical.comap φ₁ =
      ((monoidToricBoundary k c.Q).comap ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.snd uV₁ q₀)).comap ψ₁ := by
    obtain ⟨Tb, hTb⟩ := hTb
    haveI : Smooth uV := c.isBaseChart.smooth
    haveI : Smooth (pullback.snd uV q₀) := inferInstance
    haveI : Etale p₁ := MorphismProperty.of_isPullback (P := @Etale) hS_pb.flip inferInstance
    haveI : Smooth (𝔸(ULift.{u} (Fin c.m); pullback uV q₀) ↘ pullback uV q₀) := inferInstance
    haveI : Smooth (p₁ ≫ P ≫ pullback.snd uV q₀) := by
      haveI : Smooth P := by
        show Smooth (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV q₀) ↘ pullback uV q₀))
        infer_instance
      infer_instance
    have hJ : (DW.comap g).comap φ₁ =
        (Scheme.IdealSheafData.vanishingIdeal Tb).comap (p₁ ≫ P ≫ pullback.snd uV q₀) := by
      rw [← Scheme.IdealSheafData.comap_comp, hφ₁g, Scheme.IdealSheafData.comap_comp,
        c.comap_eq, hTb]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, P]
      rfl
    have h1 := Helpers_lem_tzn1_submanifold_chart.radical_comap_eq_of_comap_eq (DW.comap g) Tb φ₁
      (p₁ ≫ P ≫ pullback.snd uV q₀) hJ
    rw [h1, hTb, ← Scheme.IdealSheafData.comap_comp, hmono]
    simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, P]
  refine ⟨⟨π ⁻¹ᵁ c.V, c.r, u₁f, hbc, c.Q, c.θ, c.injective_gp, c.not_isAddUnit, c.m, U₁,
    φ₁, inferInstance, hrange, hrange2, ψ₁, hψ₁3, hpr, hcomap⟩,
    rfl, rfl, AddEquiv.refl c.Q, rfl, hS_pb.isoPullback, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hid : ∀ (x : Γ(B₁, π ⁻¹ᵁ c.V)) (hle : π ⁻¹ᵁ c.V ≤ π ⁻¹ᵁ c.V),
        (B₁.presheaf.map (homOfLE hle).op).hom x = x := by
      intro x hle
      have h0 := B₁.presheaf.map_id (Opposite.op (π ⁻¹ᵁ c.V))
      exact ConcreteCategory.congr_hom h0 x
    exact (hid _ _).symm
  · intro i
    rfl
  · rw [← Category.assoc, hS_pb.isoPullback_hom_fst]; exact hφ₁g
  · rw [hS_pb.isoPullback_hom_snd]; exact hφ₁f
  · intro q
    have e : hS_pb.isoPullback.hom ≫ pullback.fst (c.φ ≫ f) π ≫ c.ψ ≫
        (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV q₀ =
        ψ₁ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd uV₁ q₀ := by
      rw [← Category.assoc hS_pb.isoPullback.hom, hS_pb.isoPullback_hom_fst, hmono]
    exact congrArg (fun φ => φ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) e
  · intro j
    have e1 : hS_pb.isoPullback.hom ≫ pullback.fst (c.φ ≫ f) π = p₁ :=
      hS_pb.isoPullback_hom_fst
    exact (congrArg (fun φ => φ.appTop
      (c.ψ.appTop (AffineSpace.coord (pullback uV q₀) ⟨j⟩))) e1).trans (hψ₁2 ⟨j⟩).symm

end MMP
