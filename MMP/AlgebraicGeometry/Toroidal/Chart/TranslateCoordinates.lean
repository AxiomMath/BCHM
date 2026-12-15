module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Translating the free coordinates of a toroidal chart

Let `c = (V, u, Q, θ, m, φ : U ⟶ W, ψ : U ⟶ M)` be a toroidal chart of `(W, D_W, f)` at `w`
(`ToroidalChartOverBase`) over a field `k`, with model `M = 𝔸^m_S` over `S = V ×_{𝔸^r} 𝔸_Q`, and
let `y ∈ U` be a point over `w` at which the free coordinates take values `a_j ∈ k`, i.e.
`z_j(ψ(y)) = a_j`. Let `τ : M ⟶ M` be the automorphism over `S` with `τ^* z_j = z_j - a_j + 1`, and
`U' = (τ ∘ ψ)⁻¹(S × 𝔾_m^m)`. Then `y ∈ U'`, every coordinate `z_j` of `τ(ψ(y))` equals `1`, and
`(V, u, Q, θ, m, φ|_{U'}, (τ ∘ ψ)|_{U'})` is again a toroidal chart at `w`.

## Main results

* `ToroidalChartOverBase.translate_coordinates`: the translated and restricted data form a
  toroidal chart, centred so that the free coordinates of the image of `y` are all `1`.

## Implementation notes

* The point `y` is not assumed closed and `k` is an arbitrary field: the values `a_j ∈ k` are
  given, with the hypothesis that `z_j - a_j` vanishes in the residue field `κ(ψ(y))`.
* The constant `a ∈ k` as a global function on `M` is the pullback of `a` along the structure
  morphism `M ⟶ S ⟶ V ⟶ B ⟶ Spec k`, and `τ` is `AlgebraicGeometry.AffineSpace.homOfVector` of
  the structure morphism `M ⟶ S` and the functions `z_j - a_j + 1`.
* `S × 𝔾_m^m ⊆ M` is the intersection of the basic opens of the coordinates `z_j`.
* The fields of a toroidal chart which do not change (the base chart, `Q`, `θ`, `m`) or which
  are automatic for the restriction of `φ` to an open subscheme (étaleness, `f(φ(U')) ⊆ V`) are
  not repeated; the conclusion lists `w ∈ φ(U')`, étaleness of `(τ ∘ ψ)|_{U'}`, the compatibility
  `pr_V ∘ τ ∘ ψ = f ∘ φ` on `U'`, and the boundary condition, in the form of the fields
  `mem_range`, `etale_ψ`, `pr_comp_ψ`, `comap_eq` of `ToroidalChartOverBase`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Translating the coordinates of `𝔸^ι_S` by constants pulled back from `S` is an
automorphism (its inverse translates by the opposite constants). -/
private theorem isIso_translate {ι : Type u} (S : Scheme.{u}) (v : ι → Γ(S, ⊤)) :
    IsIso (AffineSpace.homOfVector (𝔸(ι; S) ↘ S)
      (fun j => AffineSpace.coord S j - (𝔸(ι; S) ↘ S).appTop.hom (v j) + 1)) := by
  let π : 𝔸(ι; S) ⟶ S := 𝔸(ι; S) ↘ S
  let τ : 𝔸(ι; S) ⟶ 𝔸(ι; S) := AffineSpace.homOfVector π
    (fun j => AffineSpace.coord S j - π.appTop.hom (v j) + 1)
  let τ' : 𝔸(ι; S) ⟶ 𝔸(ι; S) := AffineSpace.homOfVector π
    (fun j => AffineSpace.coord S j + π.appTop.hom (v j) - 1)
  have h1 : τ ≫ π = π := AffineSpace.homOfVector_over _ _
  have h1' : τ' ≫ π = π := AffineSpace.homOfVector_over _ _
  have h2 : ∀ j, τ.appTop.hom (AffineSpace.coord S j) =
      AffineSpace.coord S j - π.appTop.hom (v j) + 1 :=
    fun j => AffineSpace.homOfVector_appTop_coord _ _ _
  have h2' : ∀ j, τ'.appTop.hom (AffineSpace.coord S j) =
      AffineSpace.coord S j + π.appTop.hom (v j) - 1 :=
    fun j => AffineSpace.homOfVector_appTop_coord _ _ _
  have h3 : ∀ s : Γ(S, ⊤), τ.appTop.hom (π.appTop.hom s) = π.appTop.hom s := fun s => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1]
  have h3' : ∀ s : Γ(S, ⊤), τ'.appTop.hom (π.appTop.hom s) = π.appTop.hom s := fun s => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1']
  refine ⟨τ', ?_, ?_⟩
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1', h1, Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2', map_sub, map_add, h2, h3]
    simp only [map_one, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
    ring
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1, h1', Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, map_add, map_sub, h2', h3']
    simp only [map_one, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
    ring

/-- Evaluation of the pullback of a section at a point, in terms of the residue field map. -/
private theorem residueFieldMap_evaluation {X Y : Scheme.{u}} (g : X ⟶ Y) (p : X)
    (s : Γ(Y, ⊤)) :
    g.residueFieldMap p (Y.evaluation ⊤ (g.base p) trivial s) =
      X.evaluation ⊤ p trivial (g.appTop.hom s) :=
  Scheme.Γevaluation_naturality_apply g p s

/-- **Translating the free coordinates of a toroidal chart.** Let `c` be a toroidal chart at `w`
with model `M = 𝔸^m_S`, `S = V ×_{𝔸^r} 𝔸_Q`, and `y` a point of its source over `w` with
`z_j(ψ(y)) = a_j ∈ k`. Let `τ : M ⟶ M` be the morphism over `S` with `τ^* z_j = z_j - a_j + 1`
and `U' = (τ ∘ ψ)⁻¹(S × 𝔾_m^m)`. Then `τ` is an isomorphism over `S`, `y ∈ U'`, all coordinates
of `τ(ψ(y))` are `1`, and `(V, u, Q, θ, m, φ|_{U'}, (τ ∘ ψ)|_{U'})` is a toroidal chart at `w`:
`(τ ∘ ψ)|_{U'}` is étale, `pr_V ∘ (τ ∘ ψ)|_{U'} = f ∘ φ|_{U'}`, and
`φ|_{U'}⁻¹(D_W) = (τ ∘ ψ)|_{U'}⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)`. -/
@[mmp "lem_tzn1_log_smooth_toroidal_translation"]
public theorem ToroidalChartOverBase.translate_coordinates {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (y : c.U)
    (hy : c.φ.base y = w) (a : Fin c.m → k) :
    let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    let aQ : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    let M : Scheme.{u} := 𝔸(ULift.{u} (Fin c.m); pullback uV aQ)
    let z : Fin c.m → Γ(M, ⊤) := fun j ↦ AffineSpace.coord (pullback uV aQ) ⟨j⟩
    let const : k → Γ(M, ⊤) := fun t ↦
      ((M ↘ pullback uV aQ) ≫ pullback.fst uV aQ ≫ c.V.ι ≫ sB).appTop
        ((Scheme.ΓSpecIso (.of k)).inv t)
    let τ : M ⟶ M := AffineSpace.homOfVector (M ↘ pullback uV aQ)
      fun j ↦ z j.down - const (a j.down) + 1
    let U' : c.U.Opens := (c.ψ ≫ τ) ⁻¹ᵁ ⨅ j, M.basicOpen (z j)
    (∀ j, M.evaluation ⊤ (c.ψ.base y) trivial (z j - const (a j)) = 0) →
      IsIso τ ∧ τ ≫ (M ↘ pullback uV aQ) = M ↘ pullback uV aQ ∧ y ∈ U' ∧
        (∀ j, M.evaluation ⊤ ((c.ψ ≫ τ).base y) trivial (z j) = 1) ∧
        w ∈ Set.range (U'.ι ≫ c.φ).base ∧ Etale (U'.ι ≫ c.ψ ≫ τ) ∧
        (U'.ι ≫ c.ψ ≫ τ) ≫ (M ↘ pullback uV aQ) ≫ pullback.fst uV aQ ≫ c.V.ι =
          U'.ι ≫ c.φ ≫ f ∧
        DW.comap (U'.ι ≫ c.φ) =
          ((monoidToricBoundary k c.Q).comap
            ((M ↘ pullback uV aQ) ≫ pullback.snd uV aQ)).comap (U'.ι ≫ c.ψ ≫ τ) := by
  intro uV aQ M z const τ U' hz
  haveI := c.etale_ψ
  have hconst : ∀ t, const t = (M ↘ pullback uV aQ).appTop.hom
      ((pullback.fst uV aQ ≫ c.V.ι ≫ sB).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv t)) := by
    intro t
    show ((M ↘ pullback uV aQ) ≫ pullback.fst uV aQ ≫ c.V.ι ≫ sB).appTop.hom _ = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hτ : τ = AffineSpace.homOfVector (M ↘ pullback uV aQ)
      (fun j : ULift.{u} (Fin c.m) => AffineSpace.coord (pullback uV aQ) j -
        (M ↘ pullback uV aQ).appTop.hom
          ((pullback.fst uV aQ ≫ c.V.ι ≫ sB).appTop.hom
            ((Scheme.ΓSpecIso (.of k)).inv (a j.down))) + 1) := by
    show AffineSpace.homOfVector _ _ = _
    congr 1
  have hiso : IsIso τ := by
    rw [hτ]
    exact isIso_translate (pullback uV aQ) _
  have hτπ : τ ≫ (M ↘ pullback uV aQ) = M ↘ pullback uV aQ :=
    AffineSpace.homOfVector_over _ _
  have hτz : ∀ j, τ.appTop.hom (z j) = z j - const (a j) + 1 := fun j =>
    AffineSpace.homOfVector_appTop_coord _ _ (ULift.up j)
  have hval : ∀ j, M.evaluation ⊤ ((c.ψ ≫ τ).base y) trivial (z j) = 1 := by
    intro j
    have h1 := residueFieldMap_evaluation τ (c.ψ.base y) (z j)
    rw [hτz] at h1
    have h2 : M.evaluation ⊤ (c.ψ.base y) trivial (z j - const (a j) + 1) = 1 := by
      rw [map_add, map_one, hz j, zero_add]
    have h3 : τ.residueFieldMap (c.ψ.base y) (M.evaluation ⊤ (τ.base (c.ψ.base y)) trivial (z j))
        = τ.residueFieldMap (c.ψ.base y) 1 := by
      rw [map_one]
      exact h1.trans h2
    exact (τ.residueFieldMap (c.ψ.base y)).hom.injective h3
  have hyU : y ∈ U' := by
    show (c.ψ ≫ τ).base y ∈ ⨅ j, M.basicOpen (z j)
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    intro j
    show _ ∈ M.basicOpen (z j)
    rw [← Scheme.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) M _ trivial, hval j]
    exact one_ne_zero
  refine ⟨hiso, hτπ, hyU, hval, ⟨⟨y, hyU⟩, hy⟩, ?_, ?_, ?_⟩
  · haveI := hiso
    infer_instance
  · have h := c.pr_comp_ψ
    simp only [Category.assoc] at h ⊢
    rw [← Category.assoc τ, hτπ]
    rw [h]
  · have key : ((monoidToricBoundary k c.Q).comap
        ((M ↘ pullback uV aQ) ≫ pullback.snd uV aQ)).comap τ =
        (monoidToricBoundary k c.Q).comap ((M ↘ pullback uV aQ) ≫ pullback.snd uV aQ) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, hτπ]
    have e1 : DW.comap (U'.ι ≫ c.φ) = (DW.comap c.φ).comap U'.ι :=
      Scheme.IdealSheafData.comap_comp _ _ _
    have e2 : ((monoidToricBoundary k c.Q).comap
          ((M ↘ pullback uV aQ) ≫ pullback.snd uV aQ)).comap (U'.ι ≫ c.ψ ≫ τ) =
        ((((monoidToricBoundary k c.Q).comap
          ((M ↘ pullback uV aQ) ≫ pullback.snd uV aQ)).comap τ).comap c.ψ).comap U'.ι := by
      rw [Scheme.IdealSheafData.comap_comp _ U'.ι (c.ψ ≫ τ),
        Scheme.IdealSheafData.comap_comp _ c.ψ τ]
    rw [e1, c.comap_eq, e2, key]

end MMP
