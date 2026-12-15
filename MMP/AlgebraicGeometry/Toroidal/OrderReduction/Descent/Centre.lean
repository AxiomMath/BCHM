module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Étale descent of centres

Let `(V, D_V, f_V)` be a log smooth `B`-scheme and `c : X̃ ⟶ V` a surjective étale morphism,
`X̃` carrying the boundary `c⁻¹(D_V)_red` and the structure morphism `c ≫ f_V`. Let `(K̃, d)` be a
centre on `X̃` (`IsToroidalCentre`) and `K ⊆ 𝒪_V` an ideal sheaf whose pullback has the same ideals
of sections as `K̃`: `J_e(K 𝒪_{X̃}, d) = J_e(K̃, d)` for all `e ∈ ℤ` (`weightedSectionIdeal`). Then
`(K, d)` is a centre on `V`: a chart of `X̃` adapted to `(K̃, d)` at a point over `v ∈ V(K)`,
composed with `c`, is a chart of `V` adapted to `(K, d)` at `v`.

## Main results

* `IsToroidalCentre.of_etale_of_weightedSectionIdeal_comap_eq`: centres descend along surjective
  étale morphisms.

## Implementation notes

* `K 𝒪_{X̃}` is the scheme-theoretic preimage `K.comap c`, and `c⁻¹(D_V)_red` is the reduced
  preimage `(D_V.comap c).radical`.
* No coherence condition is imposed on `K`, which is an arbitrary `Scheme.IdealSheafData`, as in
  `IsToroidalCentre`: `V` is locally of finite type over a field, hence locally noetherian, and
  every quasi-coherent ideal sheaf on it is coherent.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- If two ideal sheaves have the same ideals of sections of weight `d ≥ 1`, then at a point `x`
the first is the unit ideal exactly when the second is; here the first is `K 𝒪_X` for `K` on `V`,
and `c x ∈ V(K)` forces `x ∈ V(K')`. -/
private theorem mem_support_of_weightedSectionIdeal_eq {X V : Scheme.{u}} (c : X ⟶ V)
    {K : V.IdealSheafData} {K' : X.IdealSheafData} {d : ℕ} (hd : 0 < d)
    (hK : ∀ e : ℤ, weightedSectionIdeal (K.comap c) d e = weightedSectionIdeal K' d e) (x : X)
    (hx : c.base x ∈ K.support) : x ∈ K'.support := by
  by_contra hx'
  have h := (weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq
    (X.fromSpecResidueField x) hd hd hK).2
  have h2 : K'.comap (X.fromSpecResidueField x) = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    refine eq_bot_iff.2 fun y hy => ?_
    have : (X.fromSpecResidueField x).base y ∈ K'.support := hy
    rw [Scheme.fromSpecResidueField_apply] at this
    exact hx' this
  have h3 := h.2 h2
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_comap] at h3
  obtain ⟨y⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
  have : y ∈ (⊥ : TopologicalSpace.Closeds (Spec (X.residueField x))) := by rw [← h3]; exact (by
    show c.base ((X.fromSpecResidueField x).base y) ∈ K.support
    rw [Scheme.fromSpecResidueField_apply]; exact hx)
  exact this.elim

set_option maxHeartbeats 4000000 in
/-- **Centres descend along surjective étale morphisms.** Let `(V, D_V, f_V)` be a log smooth
`B`-scheme, `c : X̃ ⟶ V` surjective étale, and `(K̃, d)` a centre on `X̃` with the boundary
`c⁻¹(D_V)_red` and the structure morphism `c ≫ f_V`. If `K ⊆ 𝒪_V` satisfies
`J_e(K 𝒪_{X̃}, d) = J_e(K̃, d)` for all `e ∈ ℤ`, then `(K, d)` is a centre on `V`. -/
@[mmp "lem_tzn1_al_descent_centre_adapted"]
public theorem IsToroidalCentre.of_etale_of_weightedSectionIdeal_comap_eq {k : Type u} [Field k]
    {B V X : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fV : V ⟶ B}
    {DV : V.IdealSheafData} (hV : IsLogSmoothOver sB DB fV DV) (c : X ⟶ V) [Etale c]
    [Surjective c] {K' : X.IdealSheafData} {d : ℕ}
    (hK' : IsToroidalCentre sB DB (c ≫ fV) (DV.comap c).radical K' d) {K : V.IdealSheafData}
    (hK : ∀ e : ℤ, weightedSectionIdeal (K.comap c) d e = weightedSectionIdeal K' d e) :
    IsToroidalCentre sB DB fV DV K d := by
  have hd : 0 < d := hK'.pos
  refine ⟨hd, fun v hv => ?_⟩
  obtain ⟨x, rfl⟩ := Scheme.Hom.surjective c v
  have hx : x ∈ K'.support := mem_support_of_weightedSectionIdeal_eq c hd hK x hv
  obtain ⟨ch, n, hn, r, q, hq, hJ⟩ := hK'.exists_adapted x hx
  haveI hetφ : Etale ch.φ := ch.etale_φ
  haveI hsmφ : Smooth ch.φ := inferInstance
  have hrad : (DV.comap c).radical = DV.comap c :=
    Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hV.isReduced c
  have hbd : DV.comap (ch.φ ≫ c) = ((DV.comap c).radical).comap ch.φ :=
    (Scheme.IdealSheafData.comap_comp DV ch.φ c).trans
      (congrArg (fun I => I.comap ch.φ) hrad.symm)
  let ch' : ToroidalChartOverBase sB DB fV DV (c.base x) :=
    { V := ch.V, r := ch.r, u := ch.u, isBaseChart := ch.isBaseChart, Q := ch.Q,
      addCommMonoid := ch.addCommMonoid, isToricAddMonoid := ch.isToricAddMonoid, θ := ch.θ,
      injective_gp := ch.injective_gp, not_isAddUnit := ch.not_isAddUnit, m := ch.m, U := ch.U,
      φ := ch.φ ≫ c, etale_φ := inferInstance,
      mem_range := by
        obtain ⟨y, hy⟩ := ch.mem_range
        exact ⟨y, congrArg c.base hy⟩
      range_subset := fun z hz => by
        obtain ⟨y, rfl⟩ := hz
        exact ch.range_subset ⟨y, rfl⟩
      ψ := ch.ψ, etale_ψ := ch.etale_ψ,
      pr_comp_ψ := ch.pr_comp_ψ.trans (Category.assoc ch.φ c fV).symm
      comap_eq := hbd.trans ch.comap_eq }
  have h1 : ∀ e, weightedSectionIdeal (K.comap (ch.φ ≫ c)) d e =
      weightedSectionIdeal (K'.comap ch.φ) d e := fun e => by
    rw [Scheme.IdealSheafData.comap_comp K ch.φ c,
      weightedSectionIdeal_comap_of_smooth ch.φ (K.comap c) hd e, hK e,
      ← weightedSectionIdeal_comap_of_smooth ch.φ K' hd e]
  exact ⟨ch', n, hn, r, q, hq, fun e => (h1 e).trans (hJ e)⟩

end MMP

end
