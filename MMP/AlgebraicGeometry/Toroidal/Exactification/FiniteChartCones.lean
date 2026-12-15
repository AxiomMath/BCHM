module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Exactification.BoundaryComponentLabelling
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.Analysis.Convex.Polyhedron.MinkowskiWeylCone
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BaseChangeAux

/-!
# Finitely many chart cones

Let `(W, D_W, f)` be a log smooth `B`-scheme over a base `(B, D_B)`, where `D_B = ∑_{i ∈ I} D_i`
and `W` is quasi-compact. There is a finite set `𝒞` of subsets of `ℝ^I`, each cut out by finitely
many integral linear inequalities `⟨n, s⟩ ≥ 0`, such that every `w ∈ W` has a toroidal chart
`(V, r, u, Q, θ, m, U, φ, ψ)` at `w` (a `ToroidalChartOverBase`) and a point `x̃ ∈ U`, the only
point of `U` over `w`, such that, writing `F = {q ∈ Q : χ^q(ψ(x̃)) ≠ 0}`,
`σ_F = {s ∈ Hom(Qᵍᵖ, ℝ) : s(Q) ≥ 0, s(F) = 0}`, `θ^* : σ_F → ℝ^r` for `s ↦ (s(θ(e_i)))_i`,
`b = f(w)` and `I_b = {i : u_i(b) = 0}`, every vector of `θ^*(σ_F)` vanishes outside `I_b`, and for
every injective `ι : I_b → I` the cone `ι_* pr_{I_b} θ^*(σ_F)` belongs to `𝒞`, where
`ι_* : ℝ^{I_b} → ℝ^I` is the coordinate embedding. One such injection is the labelling `ι_b` of
`IsBaseChart.existsUnique_stalkIdeal_eq_span`.

The set `𝒞` consists of the cones `ι_* pr_J θ^*(σ_F)` for the charts of a finite cover of `W`,
the faces `F` of their monoids `Q`, the subsets `J` of their coordinates and the injections
`ι : J → I`; each is rational polyhedral by Minkowski–Weyl.

## Main results

* `IsLogSmoothOver.exists_finite_chartCones`: the finitely many cones of the charts of a
  quasi-compact log smooth `B`-scheme.

## Implementation notes

* The index set `I` of the prime components of `D_B` is the support of `D_B`, and a cone is a set
  `{s | ∀ n ∈ N, 0 ≤ ∑ i, n i * s i}` with `N` a finite set of integer vectors indexed by the
  support of `D_B`.
* `u_i(b) = 0` is membership of `b` in the zero locus of `u_i`, as in
  `IsBaseChart.existsUnique_stalkIdeal_eq_span`, and `χ^q(ψ(x̃)) ≠ 0` is membership of the image of
  `x̃` in `𝔸_Q = Spec k[Q]` in the basic open set of `χ^q`. An element `s ∈ σ_F` is an additive map
  `Qᵍᵖ → ℝ` on the Grothendieck group, non-negative on `Q` and zero on `F`; `ℕ^r` is
  `ULift (Fin r) →₀ ℕ` and `e_i` is `Finsupp.single i 1`.
* The coordinate embedding `ι_* pr_{I_b}` sends `t ∈ ℝ^r` to `Function.extend ι (t ∘ val) 0`.
* Abramovich–Karu take `ι = ι_b`, the labelling of the components through `b` by the
  coordinates vanishing at `b`. Only its injectivity matters, so the statement is made for every
  injective `ι : I_b → I`; as a consequence the SNC hypothesis on `(B, D_B)`, used only to produce
  `ι_b`, is not needed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace FlattenConesAux

private theorem mem_basicOpen_appTop {X Y : Scheme} (h : X ⟶ Y) (r : Γ(Y, ⊤)) (x : X) :
    x ∈ X.basicOpen (h.appTop r) ↔ h.base x ∈ Y.basicOpen r := by
  have := Scheme.preimage_basicOpen h r
  have h2 : x ∈ h ⁻¹ᵁ Y.basicOpen r ↔ h.base x ∈ Y.basicOpen r := Iff.rfl
  rw [← h2, this]
  rfl

private theorem mem_basicOpen_toSpecΓ_comp {V : Scheme.{u}} {R : CommRingCat.{u}} (E : R ⟶ Γ(V, ⊤))
    (r : R) (z : V) :
    z ∈ V.basicOpen (E r) ↔
      (V.toSpecΓ ≫ Spec.map E).base z ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv r) := by
  rw [← mem_basicOpen_appTop]
  have h := Scheme.ΓSpecIso_inv_naturality E
  have h2 := congr_arg (fun φ => φ.hom r) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 : (V.toSpecΓ ≫ Spec.map E).appTop ((Scheme.ΓSpecIso R).inv r) = E r := by
    rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
    have h4 : (Scheme.Hom.appTop (Spec.map E)) ((Scheme.ΓSpecIso R).inv r) =
        (Scheme.ΓSpecIso Γ(V, ⊤)).inv (E r) := h2.symm
    rw [h4, Scheme.toSpecΓ_appTop]
    simp
  rw [h3]

private theorem ΓSpecIso_inv_map_apply {R S : CommRingCat.{u}} (θ : R ⟶ S) (r : R) :
    (Scheme.ΓSpecIso S).inv (θ r) =
    (Spec.map θ).appTop ((Scheme.ΓSpecIso R).inv r) := by
  have h := Scheme.ΓSpecIso_inv_naturality θ
  have h2 := congr_arg (fun φ => φ.hom r) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem mem_basicOpen_snd_of_fst {V X : Scheme.{u}} {R S : CommRingCat.{u}} (E : R ⟶ Γ(V, ⊤))
    (θ : R ⟶ S) (a : X ⟶ pullback (V.toSpecΓ ≫ Spec.map E) (Spec.map θ)) (x : X) (r : R)
    (hz : (a ≫ pullback.fst _ _).base x ∈ V.basicOpen (E r)) :
    (a ≫ pullback.snd _ _).base x ∈ (Spec S).basicOpen ((Scheme.ΓSpecIso S).inv (θ r)) := by
  rw [ΓSpecIso_inv_map_apply, mem_basicOpen_appTop]
  rw [mem_basicOpen_toSpecΓ_comp] at hz
  have key : (a ≫ pullback.fst _ _ ≫ (V.toSpecΓ ≫ Spec.map E)).base x =
      (a ≫ pullback.snd _ _ ≫ Spec.map θ).base x := by
    rw [pullback.condition]
  simp only [Scheme.Hom.comp_apply] at key hz ⊢
  rw [← key]
  exact hz

private theorem mem_basicOpen_of_ι {X : Scheme.{u}} {V : X.Opens} {r : Γ(X, V)} {z : V.toScheme}
    (h : V.ι z ∈ X.basicOpen r) : z ∈ V.toScheme.basicOpen (V.topIso.inv r) := by
  rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv] at h
  obtain ⟨z', hz', e⟩ := h
  have : z' = z := V.ι.injective e
  rwa [← this]

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The image in `𝔸_Q` of a point `x` of the source of a toroidal chart. -/
private noncomputable def chartPt (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) :
    Spec (.of (AddMonoidAlgebra k c.Q)) :=
  (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
              (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
                (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                  fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                  CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                    Γ(c.V.toScheme, ⊤)))
              (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).base x

/-- `χ^q(ψ(x)) ≠ 0`. -/
private def InFace (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (q : c.Q) : Prop :=
  chartPt c x ∈ (Spec (.of (AddMonoidAlgebra k c.Q))).basicOpen
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q q))

private theorem inFace_add (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) {q₁ q₂ : c.Q}
    (h : InFace c x (q₁ + q₂)) : InFace c x q₁ ∧ InFace c x q₂ := by
  have e : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
      (AddMonoidAlgebra.of' k c.Q (q₁ + q₂)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q₁) *
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q₂) := by
    rw [← map_mul]
    congr 1
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  unfold InFace at h ⊢
  rw [e, Scheme.basicOpen_mul] at h
  exact ⟨h.1, h.2⟩

private theorem inFace_theta_single (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (i : Fin c.r)
    (hx : f.base (c.φ.base x) ∉ B.zeroLocus {c.u i}) :
    InFace c x (c.θ (Finsupp.single ⟨i⟩ 1)) := by
  unfold InFace chartPt
  have hθ : (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) =
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
        (AddMonoidAlgebra.of' k (ULift.{u} (Fin c.r) →₀ ℕ) (Finsupp.single ⟨i⟩ 1)) := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom]
  rw [hθ]
  have := mem_basicOpen_snd_of_fst (V := c.V.toScheme)
    (R := CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))
    (S := CommRingCat.of (AddMonoidAlgebra k c.Q))
    (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)))
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)) x
    (AddMonoidAlgebra.of' k (ULift.{u} (Fin c.r) →₀ ℕ) (Finsupp.single ⟨i⟩ 1)) ?_
  · simpa only [Category.assoc] using this
  · have hE : (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤))
        (AddMonoidAlgebra.of' k (ULift.{u} (Fin c.r) →₀ ℕ) (Finsupp.single ⟨i⟩ 1)) =
        c.V.topIso.inv (c.u i) := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X (ULift.up i)) = _
      exact MvPolynomial.eval₂Hom_X' _ _ _
    refine Eq.mpr (congrArg (fun t => _ ∈ c.V.toScheme.basicOpen t) hE) ?_
    have hpr := congr_arg (fun h => h x) c.pr_comp_ψ
    simp only [Scheme.Hom.comp_apply] at hpr
    apply mem_basicOpen_of_ι
    rw [Scheme.zeroLocus_singleton] at hx
    simp only [Scheme.Hom.comp_apply]
    rw [hpr]
    simpa using hx

/-- A toroidal chart shrunk to an open neighbourhood `U'` of a point `x` of its source is a
toroidal chart at `φ(x)`. -/
private noncomputable def shrinkChart (c : ToroidalChartOverBase sB DB f DW w) (U' : c.U.Opens)
    (x : c.U) (hx : x ∈ U') : ToroidalChartOverBase sB DB f DW (c.φ.base x) :=
  haveI := c.etale_φ
  haveI := c.etale_ψ
  { c with
    isBaseChart := ⟨c.range_subset ⟨x, rfl⟩, c.isBaseChart.smooth,
      c.isBaseChart.comap_monoidToricBoundary⟩
    U := U'.toScheme
    φ := U'.ι ≫ c.φ
    etale_φ := inferInstance
    mem_range := ⟨⟨x, hx⟩, rfl⟩
    range_subset := by
      rintro _ ⟨y, rfl⟩
      exact c.range_subset ⟨U'.ι y, rfl⟩
    ψ := U'.ι ≫ c.ψ
    etale_ψ := inferInstance
    pr_comp_ψ := by
      simp only [Category.assoc]
      rw [c.pr_comp_ψ]
    comap_eq := by
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, c.comap_eq] }

end FlattenConesAux

namespace FlattenConesAux

/-- A cone generated by finitely many rational vectors, in `ℝ^ι` for a finite type `ι`, is cut out
by finitely many integral forms. -/
private theorem exists_finset_forms_of_exists_rat {ι : Type*} [Fintype ι] (C : Set (ι → ℝ))
    (h : ∃ (m : ℕ) (v : Fin m → ι → ℚ),
      C = {x | ∃ μ : Fin m → ℝ, (∀ j, 0 ≤ μ j) ∧ x = ∑ j, μ j • fun i => (v j i : ℝ)}) :
    ∃ N : Finset (ι → ℤ), C = {x | ∀ n ∈ N, 0 ≤ ∑ i, (n i : ℝ) * x i} := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨m, v, hC⟩ := h
  have hgen : {y : Fin (Fintype.card ι) → ℝ | (fun i => y (e i)) ∈ C} =
      {x | ∃ μ : Fin m → ℝ, (∀ j, 0 ≤ μ j) ∧
        x = ∑ j, μ j • fun i => ((fun k => v j (e.symm k)) i : ℝ)} := by
    ext y
    simp only [Set.mem_setOf_eq]
    rw [hC]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨μ, hμ, hy⟩
      refine ⟨μ, hμ, ?_⟩
      funext k
      have := congrFun hy (e.symm k)
      simpa [Finset.sum_apply] using this
    · rintro ⟨μ, hμ, hy⟩
      refine ⟨μ, hμ, ?_⟩
      funext i
      have := congrFun hy (e i)
      simpa [Finset.sum_apply] using this
  obtain ⟨N, c, hc⟩ := (exists_ratCone_eq_iff_exists_intForms (n := Fintype.card ι)
     {y | (fun i => y (e i)) ∈ C}).1 ⟨m, fun j k => v j (e.symm k), hgen⟩
  refine ⟨Finset.univ.image (fun k => fun i => c k (e i)), ?_⟩
  ext x
  have hx : x ∈ C ↔ (fun k => x (e.symm k)) ∈
      {y : Fin (Fintype.card ι) → ℝ | (fun i => y (e i)) ∈ C} := by
    simp
  rw [hx, hc]
  simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun k => ?_
  have : ∑ i : ι, (c k (e i) : ℝ) * x i = ∑ j, (c k j : ℝ) * x (e.symm j) := by
    rw [← Equiv.sum_comp e (fun j => (c k j : ℝ) * x (e.symm j))]
    simp
  rw [this]

/-- Evaluation of the real vector `a` on an integral vector. -/
private def evalForm {p : ℕ} (a : Fin p → ℝ) : (Fin p → ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun v => ∑ j, (v j : ℝ) * a j) (by
    intro u v; simp [add_mul, Finset.sum_add_distrib])

private theorem evalForm_apply {p : ℕ} (a : Fin p → ℝ) (v : Fin p → ℤ) :
    evalForm a v = ∑ j, (v j : ℝ) * a j := rfl

/-- The additive maps `s : M → ℝ` which are nonnegative on `P` and vanish on `Z`, evaluated at
the elements `h i`, form a cone cut out by finitely many integral forms. -/
private theorem exists_finset_forms_image {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {ι : Type*} [Fintype ι] (P Z : Finset M) (h : ι → M) :
    ∃ N : Finset (ι → ℤ),
      {t : ι → ℝ | ∃ s : M →+ ℝ, (∀ x ∈ P, 0 ≤ s x) ∧ (∀ x ∈ Z, s x = 0) ∧ ∀ i, s (h i) = t i} =
        {t | ∀ n ∈ N, 0 ≤ ∑ i, (n i : ℝ) * t i} := by
  classical
  obtain ⟨p, Φ, hΦ⟩ := Module.Finite.exists_fin' ℤ M
  choose lift hlift using hΦ
  obtain ⟨Kg, hKg⟩ := IsNoetherian.noetherian (LinearMap.ker Φ)
  set 𝒦 : Set (Fin p → ℝ) := {a | (∀ x ∈ P, 0 ≤ evalForm a (lift x)) ∧
    (∀ x ∈ Z, evalForm a (lift x) = 0) ∧ ∀ v ∈ Kg, evalForm a v = 0} with h𝒦
  have hC : {t : ι → ℝ | ∃ s : M →+ ℝ, (∀ x ∈ P, 0 ≤ s x) ∧ (∀ x ∈ Z, s x = 0) ∧
      ∀ i, s (h i) = t i} = {t | ∃ a ∈ 𝒦, ∀ i, t i = evalForm a (lift (h i))} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hP, hZ, hs⟩
      have hev : ∀ v, evalForm (fun j => s (Φ (Pi.single j 1))) v = s (Φ v) := by
        intro v
        have : v = ∑ j, v j • (Pi.single j (1 : ℤ) : Fin p → ℤ) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [this]
        simp only [map_sum, map_zsmul]
        simp only [evalForm_apply, zsmul_eq_mul]
      refine ⟨fun j => s (Φ (Pi.single j 1)), ⟨fun x hx => ?_, fun x hx => ?_, fun v hv => ?_⟩,
        fun i => ?_⟩
      · rw [hev, hlift]; exact hP x hx
      · rw [hev, hlift]; exact hZ x hx
      · rw [hev]
        have : v ∈ LinearMap.ker Φ := by rw [← hKg]; exact Submodule.subset_span hv
        rw [LinearMap.mem_ker.1 this]; simp
      · rw [hev, hlift, hs]
    · rintro ⟨a, ⟨h1, h2, h3⟩, ht⟩
      have hker : ∀ v ∈ LinearMap.ker Φ, evalForm a v = 0 := by
        have : Submodule.span ℤ (Kg : Set (Fin p → ℤ)) ≤
            LinearMap.ker (evalForm a).toIntLinearMap :=
          Submodule.span_le.2 (fun v hv => by simpa using h3 v hv)
        intro v hv
        rw [← hKg] at hv
        exact LinearMap.mem_ker.1 (this hv)
      let g : {g : (Fin p → ℤ) →+ ℝ // (Φ : (Fin p → ℤ) →+ M).ker ≤ g.ker} :=
        ⟨evalForm a, fun v hv => by simpa using hker v hv⟩
      let s := AddMonoidHom.liftOfRightInverse (Φ : (Fin p → ℤ) →+ M) lift hlift g
      have hs : ∀ v, s (Φ v) = evalForm a v := fun v =>
        AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
      have hsx : ∀ x, s x = evalForm a (lift x) := fun x => by
        conv_lhs => rw [← hlift x]
        exact hs _
      exact ⟨s, fun x hx => by rw [hsx]; exact h1 x hx, fun x hx => by rw [hsx]; exact h2 x hx,
        fun i => by rw [hsx, ht i]⟩
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Fin p → ℤ), 𝒦 = {a | ∀ c ∈ Fs, 0 ≤ evalForm a c} := by
    refine ⟨P.image lift ∪ Z.image lift ∪ Z.image (fun x => -lift x) ∪ Kg ∪
      Kg.image (fun v => -v), ?_⟩
    ext a
    simp only [h𝒦, Set.mem_setOf_eq, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩ c hc
      rcases hc with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | hc) | ⟨v, hv, rfl⟩
      · exact h1 x hx
      · exact (h2 x hx).ge
      · rw [map_neg, h2 x hx]; simp
      · exact (h3 c hc).ge
      · rw [map_neg, h3 v hv]; simp
    · intro H
      refine ⟨fun x hx => H _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))),
        fun x hx => le_antisymm ?_ (H _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))),
        fun v hv => le_antisymm ?_ (H _ (Or.inl (Or.inr hv)))⟩
      · have := H _ (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
        rw [map_neg] at this; linarith
      · have := H _ (Or.inr ⟨v, hv, rfl⟩)
        rw [map_neg] at this; linarith
  obtain ⟨m, v, hv⟩ := (exists_ratCone_eq_iff_exists_intForms 𝒦).2
    ⟨Fs.card, fun k i => (Fs.equivFin.symm k).1 i, by
      rw [hFs]
      ext a
      simp only [Set.mem_setOf_eq]
      constructor
      · intro H k; exact H _ (Fs.equivFin.symm k).2
      · intro H c hc
        have := H (Fs.equivFin ⟨c, hc⟩)
        simpa [evalForm_apply] using this⟩
  rw [hC]
  apply exists_finset_forms_of_exists_rat
  refine ⟨m, fun j i => ∑ l, ((lift (h i) l : ℤ) : ℚ) * v j l, ?_⟩
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, ht⟩
    rw [hv] at ha
    obtain ⟨μ, hμ, rfl⟩ := ha
    refine ⟨μ, hμ, ?_⟩
    funext i
    rw [ht i]
    simp only [evalForm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨∑ j, μ j • fun l => (v j l : ℝ), ?_, ?_⟩
    · rw [hv]; exact ⟨μ, hμ, rfl⟩
    · intro i
      simp only [evalForm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

/-- The cone `ι_* pr_J θ^*(σ)` of the additive maps `s` on the group completion of `Q` which are
nonnegative on the generators `gens` and vanish on `G`. -/
private def chartCone {Q : Type*} [AddCommMonoid Q] {r : ℕ} (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (gens G : Finset Q) {κ I : Type*} (e : κ → Fin r) (ι : κ → I) : Set (I → ℝ) :=
  {t | ∃ s : Algebra.GrothendieckAddGroup Q →+ ℝ,
    (∀ g ∈ gens, 0 ≤ s (Algebra.GrothendieckAddGroup.of g)) ∧
    (∀ g ∈ G, s (Algebra.GrothendieckAddGroup.of g) = 0) ∧
    Function.extend ι
      (fun i => s (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single ⟨e i⟩ 1)))) 0 = t}

private theorem exists_finset_forms_chartCone {Q : Type*} [AddCommMonoid Q] [AddMonoid.FG Q] {r : ℕ}
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (gens G : Finset Q) {κ I : Type*} [Fintype I]
    (e : κ → Fin r) (ι : κ → I) :
    ∃ N : Finset (I → ℤ), chartCone θ gens G e ι = {t | ∀ n ∈ N, 0 ≤ ∑ i, (n i : ℝ) * t i} := by
  classical
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) := by
    have : AddMonoid.FG (Algebra.GrothendieckAddGroup Q) := inferInstance
    exact Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 this)
  obtain ⟨N, hN⟩ := exists_finset_forms_image (gens.image Algebra.GrothendieckAddGroup.of)
    (G.image Algebra.GrothendieckAddGroup.of)
    (Function.extend ι
      (fun i => Algebra.GrothendieckAddGroup.of (θ (Finsupp.single ⟨e i⟩ 1))) 0)
  refine ⟨N, ?_⟩
  rw [← hN]
  ext t
  simp only [chartCone, Set.mem_setOf_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  have key : ∀ j, s (Function.extend ι
      (fun i => Algebra.GrothendieckAddGroup.of (θ (Finsupp.single ⟨e i⟩ 1))) 0 j) =
      Function.extend ι
        (fun i => s (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single ⟨e i⟩ 1)))) 0 j := by
    intro j
    have h0 : (s ∘ (0 : I → Algebra.GrothendieckAddGroup Q)) = 0 := by
      funext j; simp
    rw [Function.apply_extend s, h0]
    rfl
  simp only [key]
  exact ⟨fun h => congrFun h, fun h => funext h⟩

private theorem isOpen_range_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    IsOpen (Set.range f.base) := by
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap.isOpen_range

private theorem chartCone_eq {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (gens G : Finset c.Q)
    (hgens : AddSubmonoid.closure (gens : Set c.Q) = ⊤)
    (hG : ∀ g, g ∈ G ↔ g ∈ gens ∧ InFace c x g) {κ I : Type*} (e : κ → Fin c.r) (ι : κ → I) :
    {t : I → ℝ | ∃ s : Algebra.GrothendieckAddGroup c.Q →+ ℝ,
      (∀ q : c.Q, 0 ≤ s (Algebra.GrothendieckAddGroup.of q)) ∧
      (∀ q : c.Q, InFace c x q → s (Algebra.GrothendieckAddGroup.of q) = 0) ∧
      Function.extend ι
        (fun i => s (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single ⟨e i⟩ 1)))) 0 = t} =
    chartCone c.θ gens G e ι := by
  ext t
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s, fun g _ => h1 g, fun g hg => h2 g ((hG g).1 hg).2, h3⟩
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s, fun q => ?_, fun q => ?_, h3⟩
    · have hq : q ∈ AddSubmonoid.closure (gens : Set c.Q) := by rw [hgens]; trivial
      induction hq using AddSubmonoid.closure_induction with
      | mem g hg => exact h1 g hg
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add Algebra.GrothendieckAddGroup.of, map_add s]; exact add_nonneg ha hb
    · have hq : q ∈ AddSubmonoid.closure (gens : Set c.Q) := by rw [hgens]; trivial
      induction hq using AddSubmonoid.closure_induction with
      | mem g hg => exact fun hf => h2 g ((hG g).2 ⟨hg, hf⟩)
      | zero => simp
      | add a b _ _ ha hb =>
        intro hab
        obtain ⟨h₁, h₂⟩ := inFace_add c x hab
        rw [map_add Algebra.GrothendieckAddGroup.of, map_add s, ha h₁, hb h₂, add_zero]

end FlattenConesAux

/-- **Finitely many chart cones.** For a quasi-compact log smooth `B`-scheme `(W, D_W, f)` with
`D_B = ∑_{i ∈ I} D_i` there is a finite set `𝒞` of rational polyhedral cones in `ℝ^I` such that
every `w ∈ W` has a toroidal chart `(V, r, u, Q, θ, m, U, φ, ψ)` and a point `x̃`, the only point
of `U` over `w`, for which, with `F = {q : χ^q(ψ(x̃)) ≠ 0}` and `σ_F = {s : s(Q) ≥ 0, s(F) = 0}`,
every `s ∈ σ_F` has `s(θ(e_i)) = 0` whenever `u_i(f(w)) ≠ 0`, and for every injective
`ι : I_b → I`, `I_b = {i : u_i(f(w)) = 0}`, the cone `ι_* pr_{I_b} θ^*(σ_F)` lies in `𝒞`. -/
@[mmp "lem_tzn1_or_flatten_cones"]
public theorem IsLogSmoothOver.exists_finite_chartCones {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} [CompactSpace W] (hW : IsLogSmoothOver sB DB f DW) :
    ∃ 𝒞 : Set (Set (DB.support → ℝ)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, ∃ N : Finset (DB.support → ℤ), C = {s | ∀ n ∈ N, 0 ≤ ∑ i, (n i : ℝ) * s i}) ∧
      ∀ w : W, ∃ (c : ToroidalChartOverBase sB DB f DW w) (x : c.U),
        (∀ y : c.U, c.φ.base y = w ↔ y = x) ∧
        (∀ s : Algebra.GrothendieckAddGroup c.Q →+ ℝ,
          (∀ q : c.Q, 0 ≤ s (Algebra.GrothendieckAddGroup.of q)) →
          (∀ q : c.Q,
            (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
              (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
                (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                  fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                  CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                    Γ(c.V.toScheme, ⊤)))
              (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).base x ∈
              (Spec (.of (AddMonoidAlgebra k c.Q))).basicOpen
                ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
                  (AddMonoidAlgebra.of' k c.Q q)) →
            s (Algebra.GrothendieckAddGroup.of q) = 0) →
          ∀ i : Fin c.r, f.base w ∉ B.zeroLocus {c.u i} →
            s (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single ⟨i⟩ 1))) = 0) ∧
        ∀ ι : {i : Fin c.r // f.base w ∈ B.zeroLocus {c.u i}} → DB.support,
          Function.Injective ι →
          {t : DB.support → ℝ | ∃ s : Algebra.GrothendieckAddGroup c.Q →+ ℝ,
            (∀ q : c.Q, 0 ≤ s (Algebra.GrothendieckAddGroup.of q)) ∧
            (∀ q : c.Q,
              (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
                (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
                  (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                    fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                    CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                      Γ(c.V.toScheme, ⊤)))
                (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).base x ∈
                (Spec (.of (AddMonoidAlgebra k c.Q))).basicOpen
                  ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
                    (AddMonoidAlgebra.of' k c.Q q)) →
              s (Algebra.GrothendieckAddGroup.of q) = 0) ∧
            Function.extend ι
              (fun i ↦ s (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single ⟨i.1⟩ 1)))) 0 = t}
            ∈ 𝒞 := by
  classical
  obtain ⟨ch, -⟩ : ∃ ch : ∀ t : W, ToroidalChartOverBase sB DB f DW t, True :=
    ⟨fun t => (hW.nonempty_toroidalChartOverBase t).some, trivial⟩
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover
    (fun t : W => Set.range (ch t).φ.base) (fun t => by
      haveI := (ch t).etale_φ
      exact (FlattenConesAux.isOpen_range_of_etale (ch t).φ).mem_nhds (ch t).mem_range)
  have hgensEx : ∀ t, ∃ S : Finset (ch t).Q, AddSubmonoid.closure (S : Set (ch t).Q) = ⊤ :=
    fun t => by
      have : AddMonoid.FG (ch t).Q := inferInstance
      rw [AddMonoid.fg_def] at this
      obtain ⟨S, hS, hfin⟩ := (AddSubmonoid.fg_iff _).1 this
      exact ⟨hfin.toFinset, by simpa using hS⟩
  choose gens hgens using hgensEx
  refine ⟨{C | ∃ t ∈ T, ∃ G ∈ (gens t).powerset, ∃ J : Set (Fin (ch t).r),
    ∃ ι : J → DB.support, C = FlattenConesAux.chartCone (ch t).θ (gens t) G
      (Subtype.val : J → Fin (ch t).r) ι}, ?_, ?_, ?_⟩
  · have hsub : {C | ∃ t ∈ T, ∃ G ∈ (gens t).powerset, ∃ J : Set (Fin (ch t).r),
        ∃ ι : J → DB.support, C = FlattenConesAux.chartCone (ch t).θ (gens t) G
          (Subtype.val : J → Fin (ch t).r) ι} ⊆
        ⋃ t ∈ (T : Set W), ⋃ G ∈ (((gens t).powerset : Finset (Finset (ch t).Q)) :
          Set (Finset (ch t).Q)), ⋃ J : Set (Fin (ch t).r), ⋃ ι : J → DB.support,
          {FlattenConesAux.chartCone (ch t).θ (gens t) G (Subtype.val : J → Fin (ch t).r) ι} := by
      rintro C ⟨t, ht, G, hG, J, ι, rfl⟩
      simp only [Set.mem_iUnion]
      exact ⟨t, ht, G, hG, J, ι, rfl⟩
    refine Set.Finite.subset ?_ hsub
    exact Set.Finite.biUnion T.finite_toSet fun t _ => Set.Finite.biUnion
      (Finset.finite_toSet _) fun G _ => Set.finite_iUnion fun J =>
        Set.finite_iUnion fun ι => Set.finite_singleton _
  · rintro C ⟨t, ht, G, hG, J, ι, rfl⟩
    haveI : AddMonoid.FG (ch t).Q := inferInstance
    exact FlattenConesAux.exists_finset_forms_chartCone _ _ _ _ _
  · intro w
    obtain ⟨t, htT, x₀, hx₀⟩ : ∃ t ∈ T, w ∈ Set.range (ch t).φ.base := by
      have h' : w ∈ ⋃ t ∈ T, Set.range (ch t).φ.base := by rw [hT]; trivial
      obtain ⟨t, htT, hw⟩ := Set.mem_iUnion₂.1 h'
      exact ⟨t, htT, hw⟩
    haveI := (ch t).etale_φ
    obtain ⟨O, hxO, hO⟩ :=
      Helpers_lem_tzn1_al_submanifold_base_change_codim.exists_open_fibre_eq (ch t).φ x₀
    subst hx₀
    refine ⟨FlattenConesAux.shrinkChart (ch t) O x₀ hxO, ⟨x₀, hxO⟩, ?_, ?_, ?_⟩
    · intro y
      constructor
      · intro h
        exact Subtype.ext (hO y.1 y.2 h)
      · rintro rfl
        rfl
    · intro s _ h2 i hi
      exact h2 _ (FlattenConesAux.inFace_theta_single
        (FlattenConesAux.shrinkChart (ch t) O x₀ hxO) ⟨x₀, hxO⟩ i hi)
    · intro ι _
      have hfin : {g : (ch t).Q | g ∈ gens t ∧
          FlattenConesAux.InFace (FlattenConesAux.shrinkChart (ch t) O x₀ hxO) ⟨x₀, hxO⟩ g}.Finite :=
        (gens t).finite_toSet.subset (fun g hg => hg.1)
      refine ⟨t, htT, hfin.toFinset,
        Finset.mem_powerset.2 (fun g hg => (hfin.mem_toFinset.1 hg).1),
        {i | _ ∈ B.zeroLocus {_}}, ι, ?_⟩
      exact FlattenConesAux.chartCone_eq (FlattenConesAux.shrinkChart (ch t) O x₀ hxO)
        ⟨x₀, hxO⟩ (gens t) _ (hgens t) (fun g => hfin.mem_toFinset) Subtype.val ι

end MMP
