module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlockDescends
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.LogCleanDescends
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.MaxLogOrderDescends
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# The general construction along étale covers

Let `n ≥ 0` and let `𝓜'` be an order reduction functor on the class `𝒞_n^max`
(`IsLogOrderReductionFunctor k n true`). Let `(W, ℐ, a) ∈ 𝒞_n` and let `g_j : Y_j ⟶ W` (`j < r`) be
étale and jointly surjective, each `Y_j` a `B`-scheme via `f ∘ g_j` with boundary `g_j⁻¹(D_W)_red`,
such that `(Y_j, g_j^*ℐ, a) ∈ 𝒞_n` and every value `𝓖(𝓜')(Y_j, g_j^*ℐ, a)` of the general
construction (`generalConstruction`) is a sequence. Then `𝓖(𝓜')(W, ℐ, a)` is a sequence. This is
condition (OR3) of an order reduction functor for `𝓖(𝓜')` on `𝒞_n`.

The proof checks the two hypotheses of `IsLogOrderReductionFunctor.exists_generalConstruction_run`:
`ℐ` is logarithmically clean because each `g_j^*ℐ` is and cleanness descends along étale covers;
the number `b_0` of the first stage of the construction is the maximum of the finitely many finite
numbers of the corresponding stages on the `Y_j`; and the blocks of the construction descend along
the cover.

## Main results

* `IsLogOrderReductionFunctor.generalConstruction_ne_none_of_etale`: (OR3) for the general
  construction.

## Implementation notes

* The class `𝒞_n` is written out as in `generalConstruction`: `(B, D_B)` an SNC base, `W` a log
  smooth `B`-scheme all of whose toroidal charts have relative logarithmic dimension `≤ n`, and
  `a ≥ 1`. "Is a sequence" is `≠ none`. The étale cover and the structures on the `Y_j` are those
  of condition (OR3) in `IsLogOrderReductionFunctor`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is algebraically closed
  of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A dependent if-then-else whose negative branch is `none` and whose value is not `none` has its
condition satisfied. -/
private theorem or3_of_dite_ne_none {α : Type*} {P : Prop} {_ : Decidable P} {a : P → Option α}
    (h : dite P a (fun _ => none) ≠ none) : P := by
  by_contra hc
  exact h (dif_neg hc)

/-- **(OR3) for the general construction.** Let `n ≥ 0`, `M'` an order reduction functor on
`𝒞_n^max`, `(W, ℐ, a) ∈ 𝒞_n`, and `g_j : Y_j ⟶ W` (`j < r`) étale and jointly surjective, with
`Y_j` a `B`-scheme via `f ∘ g_j` with boundary `g_j⁻¹(D_W)_red`, such that `(Y_j, g_j^*ℐ, a) ∈ 𝒞_n`
and every `𝓖(M')(Y_j, g_j^*ℐ, a)` is a sequence. Then `𝓖(M')(W, ℐ, a)` is a sequence. -/
@[mmp "prop_tzn1_al_general_case_or_three"]
public theorem IsLogOrderReductionFunctor.generalConstruction_ne_none_of_etale {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W)
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m)
    (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W) (hg : ∀ j, Etale (g j))
    (hsurj : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (hCY : ∀ j, IsLogSmoothOver sB DB (g j ≫ f) (DW.comap (g j)).radical ∧
      ∀ (y : Y j) (c : ToroidalChartOverBase sB DB (g j ≫ f) (DW.comap (g j)).radical y),
        (c.relativeLogDimension : ℤ) ≤ n)
    (hY : ∀ j, generalConstruction k n M' sB DB (g j ≫ f) (DW.comap (g j)).radical
      ⟨𝔞.I.comap (g j), 𝔞.m⟩ ≠ none) :
    generalConstruction k n M' sB DB f DW 𝔞 ≠ none := by
  obtain ⟨hB, hW, hdim, ha⟩ := hC
  haveI : ∀ j, Etale (g j) := hg
  have hcleanY : ∀ j, IsLogClean sB (g j ≫ f) (DW.comap (g j)).radical (𝔞.I.comap (g j)) :=
    fun j => (or3_of_dite_ne_none (hY j)).elim fun _ hρ => hρ.elim fun _ hρ' => hρ'.1
  have hclean : IsLogClean sB f DW 𝔞.I := hW.isLogClean_of_etale_cover g hsurj 𝔞.I hcleanY
  have hblock := IsLogOrderReductionFunctor.equivariantValue_ne_none_of_etale hn hM' hB hW hdim
    ha hclean r Y g hg hsurj hCY hY
  refine (IsLogOrderReductionFunctor.exists_generalConstruction_run hM' hB hW hdim ha hclean
    ?_ hblock).2
  intro σ hσ
  clear hblock
  beta_reduce
  have hadm := IsLogOrderReductionFunctor.isAdmissible_of_generalConstructionStage hM' hW ha
    hclean 0 σ hσ.1 hσ.2.1 (fun i hi ↦ (hσ.2.2 i hi).2)
  have hbs := IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM' hW
    ha hclean 0 σ hσ.1 hσ.2.1 (fun i hi ↦ (hσ.2.2 i hi).2)
  have hX0 := gs_isLogSmoothOver (σ 0).2.2.2.2.2.2.1.1
  have hact0 := gs_isLogAction (σ 0).2.2.2.2.2.2.1.1
  have hJ : (cleanPart sB (σ 0).2.2.1 (σ 0).2.2.2.1 (𝔞.transform (σ 0).2.2.2.2.2.2.1.1).I).comap
        (σ 0).2.2.2.2.1.smul.left =
      (cleanPart sB (σ 0).2.2.1 (σ 0).2.2.2.1 (𝔞.transform (σ 0).2.2.2.2.2.2.1.1).I).comap
        (snd (GSTor k (σ 0).1).X (Over.mk ((σ 0).2.2.1 ≫ sB))).left := by
    letI : GrpObj (GSTor k (σ 0).1).X := torusGrp k (σ 0).1
    haveI : Smooth (GSTor k (σ 0).1).X.hom := smooth_torusMon k (σ 0).1
    letI := (σ 0).2.2.2.2.1
    exact comap_smul_cleanPart_eq_comap_snd hX0 (GSTor k (σ 0).1).X hact0 hbs.1 hbs.2
  have hgT : ∀ j, IsTestMorphism sB DB f DW sB DB (g j ≫ f) (DW.comap (g j)).radical (g j) :=
    fun j ↦ IsTestMorphism.of_smooth (g j)
  have key := fun j ↦ IsTestMorphism.exists_isReducedPullback_generalConstruction_stage hn hM' hB
    hW hdim ha hclean (hgT j) (hCY j).1 (hCY j).2 0 σ
    ⟨hσ.1, hσ.2.1, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  choose N' σY h hpair using key
  rw [CobordantSequence.iSup_logOrder_eq_iSup_iSup_logOrder_comap g hsurj
    (fun j ↦ (hpair j).2) _ hJ]
  refine (lt_top_iff_ne_top.mp ?_)
  rw [← Finset.sup_univ_eq_iSup]
  refine (Finset.sup_lt_iff bot_lt_top).2 fun j _ ↦ lt_top_iff_ne_top.2 ?_
  have htr : (MarkedIdeal.transform (⟨𝔞.I.comap (g j), 𝔞.m⟩ : MarkedIdeal (Y j))
      (σY j (N' j)).2.2.2.2.2.2.1.1).I =
      (𝔞.transform (σ 0).2.2.2.2.2.2.1.1).I.comap (h j) :=
    congrArg (fun 𝔟 : MarkedIdeal (σY j (N' j)).2.1 ↦ 𝔟.I)
      (MarkedIdeal.IsAdmissible.transform_comap_of_isReducedPullback hadm (hpair j).2)
  have hbsY := IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM'
    (hCY j).1 (𝔞 := ⟨𝔞.I.comap (g j), 𝔞.m⟩) ha (hcleanY j) (N' j) (σY j) (hpair j).1.1
    (hpair j).1.2.1 (fun i hi ↦ ((hpair j).1.2.2 i hi).2)
  have hbalY : IsBalanced sB DB (σY j (N' j)).2.2.1 (σY j (N' j)).2.2.2.1
      ((𝔞.transform (σ 0).2.2.2.2.2.2.1.1).I.comap (h j)) :=
    (congrArg (IsBalanced sB DB (σY j (N' j)).2.2.1 (σY j (N' j)).2.2.2.1) htr).mp hbsY.1
  have hcp : cleanPart sB (σY j (N' j)).2.2.1 (σY j (N' j)).2.2.2.1
      (MarkedIdeal.transform (⟨𝔞.I.comap (g j), 𝔞.m⟩ : MarkedIdeal (Y j))
        (σY j (N' j)).2.2.2.2.2.2.1.1).I =
      (cleanPart sB (σ 0).2.2.1 (σ 0).2.2.2.1 (𝔞.transform (σ 0).2.2.2.2.2.2.1.1).I).comap
        (h j) :=
    (congrArg (cleanPart sB (σY j (N' j)).2.2.1 (σY j (N' j)).2.2.2.1) htr).trans
      (CobordantSequence.IsReducedPullback.cleanPart_comap hW (hgT j)
        (σ 0).2.2.2.2.2.2.2 (hpair j).2 hbs.2 hbs.1 hbalY)
  refine (congrArg (fun J ↦ ⨆ y, logOrder (σY j (N' j)).2.2.1 (σY j (N' j)).2.2.2.1 J y ≠ ⊤)
    hcp).mp ?_
  refine (or3_of_dite_ne_none (hY j)).elim fun ρY hρY ↦ hρY.elim fun _ hρY' ↦ ?_
  refine hρY'.2.elim fun NY hNY ↦ hNY.elim fun σR hR ↦ ?_
  have U := IsLogOrderReductionFunctor.generalConstruction_runs_unique hM' (hCY j).1
    (𝔞 := ⟨𝔞.I.comap (g j), 𝔞.m⟩) ha (hcleanY j)
  intro htop
  have hlt : N' j < NY := (U.2.1 NY (N' j) σR (σY j) ρY ⟨⟨hR.1, hR.2.1, hR.2.2.1⟩, hR.2.2.2.1,
    hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2⟩ (hpair j).1).2
    (le_of_le_of_eq le_top htop.symm)
  refine (hR.2.2.1 (N' j) hlt).2.elim fun bR hbR ↦ ?_
  refine (U.1 (N' j) σR (σY j) ⟨hR.1, hR.2.1, fun i hi ↦ hR.2.2.1 i (hi.trans hlt)⟩
    (hpair j).1 (N' j) le_rfl).elim fun φ hφ ↦ ?_
  exact ENat.coe_ne_top bR (hbR.1.symm.trans (hφ.2.2.symm.trans htop))

end MMP

end
