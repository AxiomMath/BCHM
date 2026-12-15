module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.Datum
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# The coproduct of a maximal contact datum

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `(ℐ, a)` a marked ideal on `W`
and `𝔡 = (U_α, H_α)_α` a maximal contact datum of `(ℐ, a)` (`MarkedIdeal.MaximalContactDatum`). Let
`W̃ = ∐_α U_α` with summand inclusions `ι_α : U_α → W̃`, let `p : W̃ → W` be the morphism
restricting to the inclusion `U_α ⊆ W` on every summand, `D_{W̃} = p⁻¹(D_W)_red`, and let `H̃ ⊆ W̃`
be the closed subscheme cut out by the kernel of the closed immersion
`j = ∐_α (H_α ↪ U_α) : ∐_α H_α → W̃`. Then

* the `ι_α` are open immersions whose images cover `W̃`, and `p ∘ ι_α` is the inclusion of `U_α`;
* `p` is étale and surjective, and `(W̃, D_{W̃}, f ∘ p)` is a log smooth `B`-scheme;
* `ι_α⁻¹(H̃) = H_α` and `ι_α⁻¹(D_{W̃}) = D_W ∩ U_α`.

## Main results

* `MarkedIdeal.MaximalContactDatum.coproduct_cover`: the `ι_α` cover `W̃`, `p` is étale and
  surjective, `(W̃, D_{W̃}, f ∘ p)` is log smooth over `B`, and `H̃`, `D_{W̃}` restrict to `H_α`,
  `D_W ∩ U_α` on each summand.

## Implementation notes

* In Lean, `W̃` is `∐ fun α ↦ (𝔡.U α).toScheme`, `ι_α` is `CategoryTheory.Limits.Sigma.ι _ α`, `p`
  is `CategoryTheory.Limits.Sigma.desc fun α ↦ (𝔡.U α).ι`, the boundary of `W̃` is
  `(D_W.comap p).radical`, and the ideal of `H̃` is
  `(CategoryTheory.Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker`. The boundary of `U_α` is
  `D_W.comap (𝔡.U α).ι`.
* That the images of the `ι_α` cover `W̃` is
  `⨆ α, (CategoryTheory.Limits.Sigma.ι _ α).opensRange = ⊤`; the open ranges are defined since
  the summand inclusions of a coproduct of schemes are open immersions.
* The index type of `𝔡` is arbitrary (`MarkedIdeal.MaximalContactDatum`), so the coproduct
  `∐ (H_α ↪ U_α)` is one over an arbitrary index type; that its restriction to each summand is
  `H_α ↪ U_α` is checked on points, using that the summands of a coproduct of schemes are disjoint
  (`AlgebraicGeometry.sigmaι_eq_iff`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case A
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section SigmaMap

variable {ι : Type u} {X Y : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y i)

/-- In the category of schemes, the square formed by the summand inclusions and `∐ f` is
cartesian: `∐ X` restricted to the summand `Y i` of `∐ Y` is `X i`. The index type is
arbitrary. -/
private lemma isPullback_sigmaι_sigmaMap (i : ι) :
    IsPullback (Limits.Sigma.ι X i) (f i) (Limits.Sigma.map f) (Limits.Sigma.ι Y i) := by
  refine (IsOpenImmersion.isPullback _ _ _ _ (by simp) ?_).flip
  apply le_antisymm
  · rintro x ⟨y, hxy⟩
    obtain ⟨⟨j, x⟩, rfl⟩ := (sigmaMk X).surjective x
    rw [sigmaMk_mk] at hxy ⊢
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_map, Scheme.Hom.comp_apply] at hxy
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 ((sigmaι_eq_iff _ _ _ _ _).1 hxy)
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f i x, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      Limits.Sigma.ι_map]⟩

/-- A coproduct of closed immersions, over an arbitrary index type, is a closed immersion. -/
private lemma isClosedImmersion_sigmaMap [∀ i, IsClosedImmersion (f i)] :
    IsClosedImmersion (Limits.Sigma.map f) := by
  refine IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover Y) fun (i : ι) ↦ ?_
  have h := isPullback_sigmaι_sigmaMap f i
  change IsClosedImmersion (Limits.pullback.snd (Limits.Sigma.map f) (Limits.Sigma.ι Y i))
  have e : Limits.pullback.snd (Limits.Sigma.map f) (Limits.Sigma.ι Y i) =
      h.isoPullback.inv ≫ f i := by simp
  rw [e]
  infer_instance

/-- The restriction to the summand `Y i` of the ideal of `∐ f`, for closed immersions `f i`, is
the ideal of `f i`. -/
private lemma ker_sigmaMap_comap_sigmaι [∀ i, IsClosedImmersion (f i)] (i : ι) :
    (Limits.Sigma.map f).ker.comap (Limits.Sigma.ι Y i) = (f i).ker := by
  have := isClosedImmersion_sigmaMap f
  have h := (isPullback_sigmaι_sigmaMap f i).flip
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

end SigmaMap

namespace MarkedIdeal

namespace MaximalContactDatum

/-- **The coproduct of a maximal contact datum.** For a maximal contact datum `𝔡 = (U_α, H_α)` of
a marked ideal on a log smooth `B`-scheme `(W, D_W, f)`, with `W̃ = ∐ U_α`, summand inclusions
`ι_α`, `p = Sigma.desc (U_α ↪ W)`, boundary `D_{W̃} = p⁻¹(D_W)_red` and `H̃ ⊆ W̃` cut out by the
kernel of `∐ (H_α ↪ U_α)`: (i) the `ι_α` are open immersions covering `W̃` with `ι_α ≫ p` the
inclusion of `U_α`; (ii) `p` is étale and surjective and `(W̃, D_{W̃}, p ≫ f)` is log smooth;
(iii) `ι_α⁻¹(H̃) = H_α` and `ι_α⁻¹(D_{W̃}) = D_W ∩ U_α`. -/
@[mmp "lem_tzn1_al_maximal_order_value_coproduct_cover"]
public theorem coproduct_cover {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {𝔞 : MarkedIdeal W} (hW : IsLogSmoothOver sB DB f DW)
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞) :
    -- (i) the summand inclusions are open immersions covering `W̃`, over the inclusions of `U_α`
    (∀ α, IsOpenImmersion (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α)) ∧
    (⨆ α, (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α).opensRange = ⊤) ∧
    (∀ α, Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α ≫
      Limits.Sigma.desc (fun α ↦ (𝔡.U α).ι) = (𝔡.U α).ι) ∧
    -- (ii) `p` is étale and surjective, and `(W̃, p⁻¹(D_W)_red, p ≫ f)` is log smooth
    Etale (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ∧
    Surjective (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ∧
    IsLogSmoothOver sB DB
      ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
      (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
        (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical ∧
    -- (iii) restriction of `H̃` and of the boundary to the summand `U_α`
    ∀ α,
      (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.comap
          (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α) = 𝔡.H α ∧
      (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
          (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical.comap
          (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α) = DW.comap (𝔡.U α).ι := by
  set p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
  have hιp : ∀ α, Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α ≫ p = (𝔡.U α).ι := fun α ↦
    Limits.Sigma.ι_desc _ α
  have hEt : Etale p := by
    have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover fun α ↦ (𝔡.U α).toScheme) ?_
    intro (α : 𝔡.ι)
    change Etale (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α ≫ p)
    rw [hιp]
    infer_instance
  refine ⟨fun α ↦ inferInstance, ?_, hιp, hEt, ?_, hW.comp_of_smooth p, fun α ↦ ⟨?_, ?_⟩⟩
  · exact (sigmaOpenCover fun α ↦ (𝔡.U α).toScheme).iSup_opensRange
  · refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ (⨆ α, 𝔡.U α : W.Opens) := by rw [𝔡.iSup_eq_top]; trivial
    obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, rfl⟩ : x ∈ Set.range (𝔡.U α).ι := by rw [Scheme.Opens.range_ι]; exact hα
    refine ⟨Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hιp]
  · rw [ker_sigmaMap_comap_sigmaι, Scheme.IdealSheafData.ker_subschemeι]
  · rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hW.isReduced p, ← Scheme.IdealSheafData.comap_comp, hιp]

end MaximalContactDatum

end MarkedIdeal

end MMP

end
