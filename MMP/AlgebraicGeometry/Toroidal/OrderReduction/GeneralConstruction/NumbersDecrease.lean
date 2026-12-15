module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.IsoInvariants
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction

/-!
# The numbers of the general construction decrease

Let `𝓜'` be an order reduction functor for marked ideals of maximal order
(`IsLogOrderReductionFunctor k n true`), `(W, D_W, f)` a log smooth `B`-scheme and `𝔞 = (ℐ, a)` a
marked ideal on `W` with `a ≥ 1` and `ℐ` logarithmically clean. Let `σ_0, …, σ_{k+1}` be the
initial part of a run of the general construction (`generalConstruction`) on `(W, ℐ, a)` up to a
stage after `k + 1` blocks, and let `b_i = sup_{W_i} logord(ℐ_i^cln)` be the number of the stage
`i`. Then the logarithmic order of the clean part `ℐ_{k+1}^cln` of the running transform on the
last stage of `σ_{k+1}` is `< b_k` at every point, so that `b_{k+1} ≤ b_k - 1`; in particular
`b_{k+1}` is finite.

The block `τ_k`, the equivariant value of `𝓜'` on `(W_k, ℐ_k^cln, b_k)`, is an order reduction of
the marked ideal of maximal order `(ℐ_k^cln, b_k)`, so the transform of `ℐ_k^cln` along it has
logarithmic order `< b_k` everywhere; this transform is the clean part of the transform of
`(ℐ_k, a)`, which is identified with `ℐ_{k+1}` along the isomorphism of last stages through which
`σ_{k+1}` is `σ_k` followed by `τ_k`.

## Main results

* `IsLogOrderReductionFunctor.generalConstruction_number_succ_lt`: the logarithmic order of
  `ℐ_{k+1}^cln` is `< b_k` at every point of the last stage of `σ_{k+1}`, and `b_{k+1}` is a
  natural number `≤ b_k - 1`.

## Implementation notes

* The comparisons `LEqAt`, `Cat` and `Blow` of labelled sequences and the predicate `Stage N σ` of
  an initial part up to a stage after `N` blocks are written out verbatim as in
  `IsLogOrderReductionFunctor.generalConstruction_runs_unique`.
* The number of a stage is the supremum in `ℕ∞` of the logarithmic order of the clean part of the
  running transform; it is `0` on the empty scheme. The number `b_k` is given as a natural number
  `b` with `number (σ k) = b`, which `Stage (k + 1) σ` guarantees to exist.
* Only the log smoothness of `W` and `a ≥ 1` are assumed; the base need not be SNC, and no bound
  `n` on the relative logarithmic dimensions is imposed. The base field is any algebraically closed
  field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section NumbersDecreaseAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- One block of the construction lowers the logarithmic order of the clean part: if `S'` is `S₁`
followed by the equivariant value `τ` of `(ℐ^cln, b)`, the clean part of the transform along `S'`
has logarithmic order `< b` everywhere. -/
private theorem nd_step [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label)
    (hA : StepsAdm S₁ 𝔞.I 𝔞.m) (hbal' : IsBalanced sB DB fX DX (𝔞.transform S₁).I)
    {b : ℕ}
    (hb' : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S₁).I) w) = b)
    (hab : 𝔞.m ≤ b)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (GSTor k j).X (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    {Sτ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ} {lτ : Fin j → Label}
    {hlτ : Sτ.IsLabelling lτ}
    (hτ' : @equivariantValue k _ n true M' B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act
      ⟨cleanPart sB fX DX (𝔞.transform S₁).I, b⟩ =
        some ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨(Sτ, lτ), hlτ⟩⟩)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) (hφ : GSCat S₁ l₁ b Sτ lτ S' l' φ) :
    ∀ w : X', logOrder fX' DX' (cleanPart sB fX' DX' (𝔞.transform S').I) w < b := by
  have hbal : IsBalanced sB DB fX DX (S₁.transform 𝔞.I 𝔞.m) := hbal'
  have hb : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m)) w) = b := hb'
  have hτ : @equivariantValue k _ n true M' B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ act
      ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ =
        some ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨(Sτ, lτ), hlτ⟩⟩ := hτ'
  have hX := gs_isLogSmoothOver S₁
  have hactS := gs_isLogAction S₁
  have hstab := gs_stable S₁ hA
  letI : GrpObj (GSTor k m).X := torusGrp k m
  haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
  have hcln := comap_smul_cleanPart_eq_comap_snd hX (GSTor k m).X hactS hbal hstab
  have hb1 : 1 ≤ b := ha.trans hab
  have hor := CobordantSequence.isOrderReduction_of_equivariantValue_eq_some hM' S₁
    ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ hb1 hcln hτ
  have hadm : MarkedIdeal.IsAdmissible ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ Sτ :=
    hor.1
  have hadm' : MarkedIdeal.IsAdmissible ⟨S₁.transform 𝔞.I 𝔞.m, 𝔞.m⟩ Sτ :=
    MarkedIdeal.IsAdmissible.of_cleanPart hab hadm
  obtain ⟨ℐ'', hℐ''⟩ := hadm'
  have hAτ : StepsAdm Sτ (S₁.transform 𝔞.I 𝔞.m) 𝔞.m := (stepsAdm_of_isAdmissible hℐ'').2
  have hmax : MarkedIdeal.HasMaximalLogOrder fX DX
      ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ := fun w =>
    (le_iSup (fun w => logOrder fX DX (cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m)) w) w).trans
      hb.le
  have hbT := IsBalanced.transform hbal hab hmax hadm
  obtain ⟨hiso, hf, hD, -, hE⟩ := gs_cat_core S₁ l₁ b Sτ lτ S' l' φ hφ hA hAτ
  haveI := hiso
  have hXτ := gs_isLogSmoothOver Sτ
  have hD' : DXτ.comap φ = DX' := by
    rw [← hD, Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hXτ.isReduced φ]
  let α : Over.mk (fX' ≫ sB) ⟶ Over.mk (fXτ ≫ sB) :=
    Over.homMk φ (by
      change φ ≫ fXτ ≫ sB = fX' ≫ sB
      rw [← hf, Category.assoc])
  haveI : IsIso ((Over.forget (Spec (.of k))).map α) := hiso
  haveI : IsIso α := isIso_of_reflects_iso α (Over.forget _)
  have hcl : cleanPart sB fX' DX' ((Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m).comap φ) =
      (cleanPart sB fXτ DXτ (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m)).comap φ :=
    (hXτ.invariants_comap_of_isIso α hf hD'
      (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m)).2.2.2.2.2.1
  have hlo : ∀ x' : X', logOrder fX' DX'
      ((cleanPart sB fXτ DXτ (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m)).comap φ) x' =
      logOrder fXτ DXτ (cleanPart sB fXτ DXτ (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m))
        (φ.base x') :=
    (hXτ.invariants_comap_of_isIso α hf hD'
      (cleanPart sB fXτ DXτ (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m))).1
  have hc : cleanPart sB fXτ DXτ (Sτ.transform (S₁.transform 𝔞.I 𝔞.m) 𝔞.m) =
      Sτ.transform (cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m)) b := hbT.2
  have hsupp : (MarkedIdeal.transform ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩
      Sτ).logSupport fXτ DXτ = ∅ := hor.2
  intro w
  show logOrder fX' DX' (cleanPart sB fX' DX' (S'.transform 𝔞.I 𝔞.m)) w < b
  rw [hE, hcl, hlo, hc]
  refine lt_of_not_ge fun hz => ?_
  have hz' : φ.base w ∈ (MarkedIdeal.transform
      ⟨cleanPart sB fX DX (S₁.transform 𝔞.I 𝔞.m), b⟩ Sτ).logSupport fXτ DXτ := hz
  rw [hsupp] at hz'
  exact hz'

/-- `nd_step` for the labelled sequences of a run. -/
private theorem nd_stage_step [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (σ0 σ1 : GSSigma sB DB f DW) {b : ℕ}
    (hb : (⨆ w : σ0.2.1, logOrder σ0.2.2.1 σ0.2.2.2.1
      (cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I) w) = b)
    (hab : 𝔞.m ≤ b)
    (τ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB σ0.2.2.1 σ0.2.2.2.1 m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2})
    (hτ : @equivariantValue k _ n true M' B σ0.2.1 sB DB σ0.2.2.1 σ0.2.2.2.1
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
        σ0.1).X _ σ0.2.2.2.2.1
      ⟨cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I, b⟩ = some τ)
    (φ : σ1.2.1 ⟶ τ.2.1)
    (hφ : GSCat σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
      τ.2.2.2.2.2.2.1.2 σ1.2.2.2.2.2.2.1.1 σ1.2.2.2.2.2.2.1.2 φ)
    (IH : StepsAdm σ0.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I) :
    ∀ w : σ1.2.1, logOrder σ1.2.2.1 σ1.2.2.2.1
      (cleanPart sB σ1.2.2.1 σ1.2.2.2.1 (𝔞.transform σ1.2.2.2.2.2.2.1.1).I) w < b := by
  rcases σ0 with ⟨m, X, fX, DX, act, t, ⟨⟨S₁, l₁⟩, hl₁⟩⟩
  rcases σ1 with ⟨n', X', fX', DX', act', t', ⟨⟨S', l'⟩, hl'⟩⟩
  rcases τ with ⟨j, Xτ, fXτ, DXτ, actτ, tτ, ⟨⟨Sτ, lτ⟩, hlτ⟩⟩
  exact nd_step hM' ha S₁ l₁ IH.1 IH.2 hb hab hτ S' l' φ hφ

/-- A value `< b` in `ℕ∞` is at most `b - 1`. -/
private theorem nd_le_pred {x : ℕ∞} {b : ℕ} (h : x < b) : x ≤ ((b - 1 : ℕ) : ℕ∞) := by
  lift x to ℕ using ne_top_of_lt h
  norm_cast at h ⊢
  omega

/-- A value bounded by a natural number is a natural number. -/
private theorem nd_exists_eq {x : ℕ∞} {c : ℕ} (h : x ≤ c) : ∃ b' : ℕ, x = b' ∧ b' ≤ c := by
  lift x to ℕ using ne_top_of_le_ne_top (ENat.coe_ne_top c) h
  exact ⟨x, rfl, by exact_mod_cast h⟩

/-- If a function to `ℕ∞` is everywhere `< b₀ = b`, then it is everywhere `< b` and its supremum
is a natural number `≤ b - 1`. -/
private theorem nd_conclude {ι : Sort*} {g : ι → ℕ∞} {b₀ b : ℕ} (h : ∀ w, g w < b₀)
    (e : (b₀ : ℕ∞) = b) :
    (∀ w, g w < b) ∧ ∃ b' : ℕ, (⨆ w, g w) = b' ∧ b' ≤ b - 1 := by
  have hlt : ∀ w, g w < b := fun w => (h w).trans_eq e
  exact ⟨hlt, nd_exists_eq (iSup_le fun w => nd_le_pred (hlt w))⟩

/-- The conclusion of `IsLogOrderReductionFunctor.generalConstruction_number_succ_lt` for abstract
comparison predicates `Cat` and `Blow` implying the concrete ones. -/
private theorem nd_key [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hclean : IsLogClean sB f DW 𝔞.I) (σ : ℕ → GSSigma sB DB f DW)
    (Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop)
    (Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop)
    (hCD : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)}
        (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
        {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
        {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
          (Over.mk (fXτ ≫ sB))}
        {tτ : Fin j → Γ(Xτ, ⊤)}
        (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
        (σ' : GSSigma sB DB f DW),
        Cat S₁ l₁ b τ lτ σ' → ∃ φ : σ'.2.1 ⟶ Xτ,
          GSCat S₁ l₁ b τ lτ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2 φ)
    (hBD : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)}
        (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
        (K : X.IdealSheafData) (d : ℕ) (μ : Label) (σ' : GSSigma sB DB f DW),
        Blow S l K d μ σ' → GSBlow S l K d μ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2)
    (h0 : monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩)
    (h0' : monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0))
    (K : ℕ)
    (hstep : ∀ i < K + 1,
      IsBalanced sB DB (σ i).2.2.1 (σ i).2.2.2.1
          (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I ∧
      ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
          (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
          w) = b ∧ 𝔞.m ≤ b ∧
        ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
            (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
              (σ i).1).X _ (σ i).2.2.2.2.1
            ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
              (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
          Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
            τ.2.2.2.2.2.2.1.2 (σ (i + 1)))
    (b : ℕ)
    (hb : (⨆ w : (σ K).2.1, logOrder (σ K).2.2.1 (σ K).2.2.2.1
      (cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I) w) = b) :
    (∀ w : (σ (K + 1)).2.1, logOrder (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
        (cleanPart sB (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
          (𝔞.transform (σ (K + 1)).2.2.2.2.2.2.1.1).I) w < b) ∧
      ∃ b' : ℕ, (⨆ w : (σ (K + 1)).2.1, logOrder (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
        (cleanPart sB (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
          (𝔞.transform (σ (K + 1)).2.2.2.2.2.2.1.1).I) w) = b' ∧ b' ≤ b - 1 := by
  have hK : StepsAdm (σ K).2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I :=
    gs_key hM' hW ha hclean σ Cat Blow hCD hBD h0 h0' K
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi) |>.2)
  exact (hstep K K.lt_succ_self).2.elim fun b₀ hb' =>
    hb'.2.2.elim fun τ hτ' =>
      (hCD _ _ _ _ _ (σ (K + 1)) hτ'.2).elim fun φ hφ =>
        nd_conclude (nd_stage_step hM' ha (σ K) (σ (K + 1)) hb'.1 hb'.2.1 τ hτ'.1 φ hφ hK)
          (hb'.1.symm.trans hb)

end NumbersDecreaseAux

/-- **The numbers of the general construction decrease.** Let `M'` be an order reduction functor
for marked ideals of maximal order, `(W, D_W, f)` a log smooth `B`-scheme and `𝔞 = (ℐ, a)` a marked
ideal on `W` with `a ≥ 1` and `ℐ` logarithmically clean. If `σ_0, …, σ_{K+1}` is the initial part
of a run of the general construction on `(W, ℐ, a)` up to a stage after `K + 1` blocks and `b` is
the number `b_K` of its stage `K`, then the logarithmic order of the clean part `ℐ_{K+1}^cln` of
the running transform is `< b` at every point of the last stage of `σ_{K+1}`, and the number of the
stage `K + 1` is a natural number `≤ b - 1`. -/
@[mmp "prop_tzn1_al_general_case_numbers_decrease"]
public theorem IsLogOrderReductionFunctor.generalConstruction_number_succ_lt
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) (K : ℕ)
    (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)),
      {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
        p.1.IsLabelling p.2}) :
    -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
    -- identification `φ` of their last stages
    let LEqAt : ∀ {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
        {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
          (Over.mk (fX₁ ≫ sB))}
        {t₁ : Fin n₁ → Γ(X₁, ⊤)},
        CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
        ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
          {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB))}
          {t₂ : Fin n₂ → Γ(X₂, ⊤)},
        CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ φ ↦
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
              (fun _ φ ↦ φ = 𝟙 W)
              (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
            CobordantSequence.rec
              (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
              (fun _ _ _ ↦ False)
              (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
                l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
                ∃ φ₀ : X₂₀ ⟶ X₁₀,
                  ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                  (∀ e : ℤ,
                    (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                  IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
              S₂ l₂ φ)
          S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ
    -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
    -- being replaced by `(b, λ)`
    let Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ b {_ Xτ _ _ _ _} τ lτ σ ↦
        ∃ φ : σ.2.1 ⟶ Xτ,
          CobordantSequence.rec
            (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
              ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
                (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
                  (Over.mk (fX' ≫ sB)))
                (t' : Fin n' → Γ(X', ⊤)),
                CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
                  (X' ⟶ Xτ) → Prop)
            (fun _ _ _ _ _ _ _ _ S' l' φ ↦ LEqAt S₁ l₁ S' l' φ)
            (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
              CobordantSequence.rec
                (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
                (fun _ _ _ ↦ False)
                (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
                  l' (Fin.last m') =
                      ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
                  ∃ φ₀ : X'₀ ⟶ Xτ₀,
                    ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
                    (∀ e : ℤ,
                      (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
                    IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
                S' l' φ)
            τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
            σ.2.2.2.2.2.2.1.2 φ
    -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with label `μ`
    let Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ X _ _ _ _} S l K d μ σ ↦
        CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
          (fun _ _ ↦ False)
          (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
            l' (Fin.last m') = μ ∧
            ∃ φ₀ : X'₀ ⟶ X, LEqAt S l S'₀ (Fin.init l') φ₀ ∧
              ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
          σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2
    -- the number `b_i = sup logord(ℐ_i^cln)` of a stage, in `ℕ∞`
    let number : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → ℕ∞ := fun S ↦
      ⨆ w : S.2.1, logOrder S.2.2.1 S.2.2.2.1
        (cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I) w
    -- `σ 0, …, σ N` is the initial part of a run of the general construction on `(W, ℐ, a)`, up
    -- to a stage of Step 2 after Step 1 and `N` blocks
    let Stage : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun N σ ↦
      -- Step 1
      (monomialSaturation sB f DW 𝔞.I = ⊤ →
        σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
      -- Step 2, `N` blocks: `ℐ_i` balanced, `a ≤ b_i < ∞`, `τ_i` a sequence, appended
      (∀ i < N,
        IsBalanced sB DB (σ i).2.2.1 (σ i).2.2.2.1
          (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I ∧
        ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
            (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
            w) = b ∧ 𝔞.m ≤ b ∧
          ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
              (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                (σ i).1).X _ (σ i).2.2.2.2.1
              ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
                (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
            Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
              τ.2.2.2.2.2.2.1.2 (σ (i + 1)))
    -- after `K + 1` blocks, with `b = b_K` the number of the stage `K`: `logord(ℐ_{K+1}^cln) < b`
    -- everywhere on the last stage, and `b_{K+1}` is a natural number `≤ b - 1`
    Stage (K + 1) σ → ∀ b : ℕ, number (σ K) = b →
      (∀ w : (σ (K + 1)).2.1, logOrder (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
        (cleanPart sB (σ (K + 1)).2.2.1 (σ (K + 1)).2.2.2.1
          (𝔞.transform (σ (K + 1)).2.2.2.2.2.2.1.1).I) w < b) ∧
      ∃ b' : ℕ, number (σ (K + 1)) = b' ∧ b' ≤ b - 1 := by
  intro LEqAt Cat Blow number Stage hS b hb
  exact nd_key hM' hW ha hclean σ Cat Blow
    (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
    (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) hS.1 hS.2.1 K hS.2.2 b hb

end MMP

end
