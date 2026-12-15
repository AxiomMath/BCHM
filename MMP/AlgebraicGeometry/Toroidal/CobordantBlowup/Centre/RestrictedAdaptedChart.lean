module
public import MMP.AlgebraicGeometry.Toroidal.Chart.RestrictToSubmanifold
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SubmanifoldAdaptedChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs

/-!
# Adapted charts of the restriction of a centre to a submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `J = K^{1/d}` a centre on `W`
(`IsToroidalCentre`) and `H ⊆ W` a `B`-submanifold of codimension `l` (`IsSubmanifoldOverBase`)
with `𝓘_H ⊆ J_1` (`weightedSectionIdeal`). Every point `w ∈ H ∩ V(K)` has a toroidal chart
`(φ, ψ)` adapted to `(K, d)`, with parameters `z_1, …, z_n` (`l ≤ n`) and monomials
`χ^{q_1}, …, χ^{q_r}`, such that `𝓘_H 𝒪_U = (ψ^* z_1, …, ψ^* z_l)`; and the restricted chart
`(φ_H, ψ_H)` of `H` at `w` of `ToroidalChartOverBase.exists_chart_subscheme_of_comap_eq` is
adapted to `(K 𝒪_H, d)`, with parameters `z_{l+1}, …, z_n` and the same monomials
`χ^{q_1}, …, χ^{q_r}`.

## Main results

* `IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase`: a chart adapted to
  `(K, d)` in which `H` is cut out by the first `l` parameters, whose restriction to `H` is
  adapted to `(K 𝒪_H, d)`.

## Implementation notes

* The submanifold is given by its ideal sheaf `H : W.IdealSheafData`; the point `w ∈ H` is a
  point `h` of `H.subscheme` and the chart is at `H.subschemeι.base h`. The restricted ideal
  `K 𝒪_H` is `K.comap H.subschemeι`, the boundary `D_H` is `(D_W.comap H.subschemeι).radical` and
  `f|_H` is `H.subschemeι ≫ f`. The inclusion `𝓘_H ⊆ J_1` is `H ≤ weightedSectionIdeal K d 1`.
* Adaptedness of `(φ, ψ)` is the condition of `IsToroidalCentre.exists_adapted`, written out word
  for word, for the parameters `z_i` with index `< n`. The restricted chart is recorded by the
  conditions of `ToroidalChartOverBase.exists_chart_subscheme_of_comap_eq`, which determine `φ_H`
  and `ψ_H` (the coordinates of `ψ_H` are `ψ^* z_{l+1}, …, ψ^* z_m` on `U_H`), and its
  adaptedness is the same condition for `K 𝒪_H 𝒪_{U_H} = (K.comap H.subschemeι).comap φ_H` with
  the parameters of `𝔸^{m-l}` of index `< n - l`, that is `z_{l+1}, …, z_n`.
* Włodarczyk works over `ℂ`. The base field here is any field of characteristic zero, which the
  construction of a chart in which `H` is cut out by parameters uses through logarithmic
  derivations, together with the log smoothness of `(W, D_W, f)`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Adapted charts of the restricted centre.** Let `(K, d)` be a centre on a log smooth
`B`-scheme `(W, D_W, f)` over a field of characteristic zero and `H` a `B`-submanifold of
codimension `l` with `𝓘_H ⊆ J_1(K, d)`. Every point `h` of `H` lying over `V(K)` has a toroidal
chart `(φ, ψ)` of `W` adapted to `(K, d)` with parameters `z_1, …, z_n`, `l ≤ n`, and non-unit
monomials `χ^{q_1}, …, χ^{q_r}`, such that `𝓘_H 𝒪_U = (ψ^* z_1, …, ψ^* z_l)`, and the restriction
`(φ_H, ψ_H)` of `(φ, ψ)` to `U_H = φ⁻¹(H)` is a toroidal chart of `(H, D_H, f|_H)` at `h` adapted
to `(K 𝒪_H, d)` with parameters `z_{l+1}, …, z_n` and the same monomials. -/
@[mmp "lem_tzn1_cb_restricted_adapted_chart"]
public theorem IsToroidalCentre.exists_adapted_subscheme_of_isSubmanifoldOverBase
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d)
    {H : W.IdealSheafData} {l : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H l)
    (hHK : H ≤ weightedSectionIdeal K d 1) (h : H.subscheme)
    (hhK : H.subschemeι.base h ∈ K.support) :
    ∃ (c : ToroidalChartOverBase sB DB f DW (H.subschemeι.base h)) (n : ℕ) (hn : n ≤ c.m)
      (r : ℕ) (q : Fin r → c.Q) (hl : l ≤ n),
      -- `u : V ⟶ 𝔸^r`, the morphism of the base chart
      let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤))
      -- `𝔸_Q ⟶ 𝔸^r`, induced by `θ`
      let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
      -- the monomial `χ^q` as a global section of `𝔸_Q`
      let χ : c.Q → Γ(Spec (.of (AddMonoidAlgebra k c.Q)), ⊤) := fun p ↦
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single p 1)
      -- `U_H = φ⁻¹(H)`, a closed subscheme of `U`
      let IH := H.comap c.φ
      (∀ j, ¬ IsAddUnit (q j)) ∧
      -- `(φ, ψ)` is adapted to `(K, d)` with parameters `z_1, …, z_n` and monomials `χ^{q_j}`
      (∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e =
        weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span
          ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
              {i | i.down.val < n} ∪
            Set.range fun j ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) ≫
              pullback.snd uV θA).appTop (χ (q j))))) d e) ∧
      -- `𝓘_H 𝒪_U = (z_1, …, z_l)`
      IH = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
        fun i : Fin l ↦ c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE (hl.trans hn) i⟩))) ∧
      -- the restricted chart `(φ_H, ψ_H)` of `H`, adapted to `(K 𝒪_H, d)` with parameters
      -- `z_{l+1}, …, z_n` and monomials `χ^{q_j}`
      ∃ (φH : IH.subscheme ⟶ H.subscheme)
        (ψH : IH.subscheme ⟶ 𝔸(ULift.{u} (Fin (c.m - l)); pullback uV θA)),
        φH ≫ H.subschemeι = IH.subschemeι ≫ c.φ ∧
        ψH ≫ (𝔸(ULift.{u} (Fin (c.m - l)); pullback uV θA) ↘ pullback uV θA) =
          IH.subschemeι ≫ c.ψ ≫
            (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) ∧
        (∀ j : Fin (c.m - l), ψH.appTop (AffineSpace.coord _ ⟨j⟩) =
          (IH.subschemeι ≫ c.ψ).appTop (AffineSpace.coord _
            ⟨Fin.cast (Nat.add_sub_cancel' (hl.trans hn)) (Fin.natAdd l j)⟩)) ∧
        Etale φH ∧
        h ∈ Set.range φH.base ∧
        Set.range (φH ≫ H.subschemeι ≫ f).base ⊆ (c.V : Set B) ∧
        Etale ψH ∧
        ψH ≫ (𝔸(ULift.{u} (Fin (c.m - l)); pullback uV θA) ↘ pullback uV θA) ≫
            pullback.fst uV θA ≫ c.V.ι =
          φH ≫ H.subschemeι ≫ f ∧
        (DW.comap H.subschemeι).radical.comap φH =
          ((monoidToricBoundary k c.Q).comap
            ((𝔸(ULift.{u} (Fin (c.m - l)); pullback uV θA) ↘ pullback uV θA) ≫
              pullback.snd uV θA)).comap ψH ∧
        ∀ e : ℤ, weightedSectionIdeal ((K.comap H.subschemeι).comap φH) d e =
          weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span
            ((fun i : ULift.{u} (Fin (c.m - l)) ↦ ψH.appTop (AffineSpace.coord _ i) ^ d) ''
                {i | i.down.val < n - l} ∪
              Set.range fun j ↦ (ψH ≫
                (𝔸(ULift.{u} (Fin (c.m - l)); pullback uV θA) ↘ pullback uV θA) ≫
                pullback.snd uV θA).appTop (χ (q j))))) d e := by
  have hw : H.subschemeι.base h ∈ H.support := by
    have : H.subschemeι.base h ∈ Set.range H.subschemeι.base := ⟨h, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι] at this
  unfold IsSubmanifoldOverBase at hH
  have h0 := hH _ hw
  obtain ⟨U, hwU, s, hP⟩ := h0
  have hrel := hP.1
  have hHU := hP.2
  clear hP
  have hHJ : H.ideal U ≤ (weightedSectionIdeal K d 1).ideal U :=
    Scheme.IdealSheafData.le_def.1 hHK U
  have key := IsToroidalCentre.exists_adapted_of_isRelativeParameters hW hK H hhK U hwU s hrel
    hHU hHJ
  obtain ⟨c, n, hn, r, q, hl, hφ, hq, hadapt, hcoord, hideal⟩ := key
  have restr := ToroidalChartOverBase.exists_chart_subscheme_of_comap_eq H h c (hl.trans hn) hideal
  refine ⟨c, n, hn, r, q, hl, ?_⟩
  intro uV θA χ IH
  refine ⟨hq, hadapt, hideal, ?_⟩
  obtain ⟨φH, ψH, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := restr
  refine ⟨φH, ψH, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro e
  have hKH : (K.comap H.subschemeι).comap φH = (K.comap c.φ).comap IH.subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1]
  rw [hKH, (weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq IH.subschemeι hK.pos hK.pos
    hadapt).1 e,
    Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image']
  refine congrArg (fun I => weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop I) d e) ?_
  have hvan : ∀ i : Fin l, IH.subschemeι.appTop
      (c.ψ.appTop (AffineSpace.coord (pullback uV θA) ⟨Fin.castLE (hl.trans hn) i⟩)) = 0 := by
    intro i
    have key : ∀ I : c.U.IdealSheafData, I = Scheme.IdealSheafData.ofIdealTop (Ideal.span
        (Set.range fun i : Fin l ↦
          c.ψ.appTop (AffineSpace.coord (pullback uV θA) ⟨Fin.castLE (hl.trans hn) i⟩))) →
        I.subschemeι.appTop
          (c.ψ.appTop (AffineSpace.coord (pullback uV θA) ⟨Fin.castLE (hl.trans hn) i⟩)) = 0 := by
      rintro I rfl
      exact Helpers_lem_tzn1_submanifold_chart.appTop_subschemeι_ofIdealTop_eq_zero _ ⟨i, rfl⟩
    exact key IH hideal
  exact Helpers_lem_tzn1_cb_restricted_adapted_chart.span_image_restrict_eq IH.subschemeι hl hn c.ψ
    ψH (pullback.snd uV θA) (fun j => χ (q j)) hK.pos hvan h2 h3

end MMP
