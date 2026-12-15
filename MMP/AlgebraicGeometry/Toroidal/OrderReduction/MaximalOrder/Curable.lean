module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.MaximalOrderCase
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Curable
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.DatumExistsFinite
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.OrderReductionClass
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SmoothPullbackCommute
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.RestrictedBaseChange
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.MaximalOrderCase

/-!
# The maximal order construction is curable

Let `n ≥ 0`. For `m ≥ -1`, write `𝒞_m` for the class of triples `(W, ℐ, a)` of a logarithmic scheme
`W`, an ideal `ℐ` on `W` and a positive integer `a`, of relative logarithmic dimension `≤ m`, and
`𝒞_n^max ⊆ 𝒞_n` for the triples of maximal order. Let `𝓕'` be an order reduction functor on
`𝒞_{n-1}` (`IsLogOrderReductionFunctor k (n - 1) false`) which is curable on `𝒞_{n-1}`
(`IsCurableLogOrderReductionFunctor k (n - 1) false`). Then the maximal order construction `𝓜(𝓕')`
(`maximalOrderConstruction`) is curable on `𝒞_n^max`
(`IsCurableLogOrderReductionFunctor k n true`).

For `(W, ℐ, a) ∈ 𝒞_n^max` with `W` quasi-projective, a maximal contact datum for `(W, ℐ, a)` with
finite index set has a quasi-projective maximal contact `H̃`, and the restriction `𝒞̃` to `H̃` of
the coefficient ideal of `ℐ`, marked with the factorial `a!`, gives a triple `(H̃, 𝒞̃, a!)` in
`𝒞_{n-1}`. A base modification curing `𝓕'` at `(H̃, 𝒞̃, a!)` also cures `𝓜(𝓕')` at
`(W, ℐ, a)`: for every base change `W''` of `W` along a base modification curing `𝓕'` at
`(H̃, 𝒞̃, a!)`, the maximal contact datum for `(W, ℐ, a)` base changes to a maximal contact datum
on `W''` whose restricted coefficient ideal is the pullback of `𝒞̃`.

## Main results

* `IsCurableLogOrderReductionFunctor.maximalOrderConstruction`: if `n ≥ 0` and `𝓕'` is a curable
  order reduction functor on `𝒞_{n-1}`, then `𝓜(𝓕')` is curable on `𝒞_n^max`.

## Implementation notes

The base field `k` is algebraically closed of characteristic zero, as in
`IsLogOrderReductionFunctor.maximalOrderConstruction`: maximal contact data are constructed only
over an algebraically closed field of characteristic zero.

A maximal contact datum on `W''` is not formed. Instead, the étale cover `p : W̃ ⟶ W` of a
maximal contact datum on `W` is pulled back along the projection `g : W'' ⟶ W`, which gives an
étale surjective cover of `W''` by `W̃ ×_W W''`, carrying a maximal contact which is a base change
of `H̃`. A value of `𝓕'` on the base change of `H̃` to `W̃ ×_W W''` gives a value of `𝓕'` at the
restricted coefficient ideal of any maximal contact datum on `W''`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma curable_qc_ι {W : Scheme.{u}} [TopologicalSpace.NoetherianSpace W] (U : W.Opens) :
    QuasiCompact U.ι :=
  ⟨fun s _ _ => by
    rw [Topology.IsEmbedding.isCompact_iff U.ι.isOpenEmbedding.isEmbedding]
    exact TopologicalSpace.NoetherianSpace.isCompact _⟩

private lemma curable_qc_closed {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    QuasiCompact i :=
  ⟨fun s _ hs => i.isClosedEmbedding.isCompact_preimage hs⟩

private lemma curable_hqp_comp {X Y S : Scheme.{u}} (i : X ⟶ Y) (g : Y ⟶ S) [IsImmersion i]
    [QuasiCompact i] (h : IsHQuasiProjective g) : IsHQuasiProjective (i ≫ g) := by
  obtain ⟨n, j, hj, hqc, hcomp⟩ := h
  exact ⟨n, i ≫ j, inferInstance, inferInstance, by rw [Category.assoc, hcomp]⟩

/-- The coproduct over `Option α` of a family of schemes is the binary coproduct of the coproduct
over `α` and the extra summand. -/
private noncomputable def curable_optIso {α : Type u} (Z : Option α → Scheme.{u}) :
    ((∐ fun a => Z (some a)) ⨿ Z none) ≅ ∐ Z where
  hom := Limits.coprod.desc (Limits.Sigma.desc fun a => Limits.Sigma.ι Z (some a))
    (Limits.Sigma.ι Z none)
  inv := Limits.Sigma.desc fun o => Option.casesOn o
    (motive := fun o => Z o ⟶ ((∐ fun a => Z (some a)) ⨿ Z none))
    Limits.coprod.inr (fun a => Limits.Sigma.ι (fun a => Z (some a)) a ≫ Limits.coprod.inl)
  hom_inv_id := by
    apply Limits.coprod.hom_ext
    · apply Limits.Sigma.hom_ext; intro a; simp
    · simp
  inv_hom_id := by
    apply Limits.Sigma.hom_ext; intro o; cases o <;> simp

/-- A finite coproduct of quasi-projective morphisms to `S` is quasi-projective. -/
private lemma curable_hqp_sigma {S : Scheme.{u}} (α : Type u) [Finite α] :
    ∀ (Z : α → Scheme.{u}) (f : ∀ a, Z a ⟶ S),
      (∀ a, IsHQuasiProjective (f a)) → IsHQuasiProjective (Limits.Sigma.desc f) := by
  refine Finite.induction_empty_option
    (P := fun α : Type u => ∀ (Z : α → Scheme.{u}) (f : ∀ a, Z a ⟶ S),
      (∀ a, IsHQuasiProjective (f a)) → IsHQuasiProjective (Limits.Sigma.desc f)) ?_ ?_ ?_ α
  · intro α β e h Z f hf
    have h1 := h (fun a => Z (e a)) (fun a => f (e a)) (fun a => hf _)
    refine Stacks.HProjective.isHQuasiProjective_of_iso
      (Limits.Sigma.whiskerEquiv e (fun a => Iso.refl _)) (Iso.refl S) ?_ h1
    apply Limits.Sigma.hom_ext; intro a; simp
  · intro Z f hf
    have hi : Limits.IsInitial (∐ Z) :=
      Limits.IsInitial.ofUniqueHom (fun Y => Limits.Sigma.desc (fun a => PEmpty.elim a))
        (fun Y m => Limits.Sigma.hom_ext _ _ (fun a => PEmpty.elim a))
    haveI := isInitial_iff_isEmpty.1 ⟨hi⟩
    let i : (∐ Z) ⟶ projectiveSpaceOver 0 S := Limits.Sigma.desc (fun a => PEmpty.elim a)
    haveI := isOpenImmersion_of_isEmpty i
    have hqc : QuasiCompact i := ⟨fun s _ _ => by
      rw [Set.eq_empty_of_isEmpty (i ⁻¹' s)]; exact isCompact_empty⟩
    have heq : i ≫ (projectiveSpaceOver 0 S ↘ S) = Limits.Sigma.desc f :=
      Limits.Sigma.hom_ext _ _ (fun a => PEmpty.elim a)
    exact ⟨0, i, inferInstance, hqc, heq⟩
  · intro α _ h Z f hf
    have h1 := h (fun a => Z (some a)) (fun a => f (some a)) (fun a => hf _)
    have h2 := isHQuasiProjective_coprodDesc' h1 (hf none)
    refine Stacks.HProjective.isHQuasiProjective_of_iso (curable_optIso Z) (Iso.refl S) ?_ h2
    apply Limits.coprod.hom_ext
    · apply Limits.Sigma.hom_ext; intro a; simp [curable_optIso]
    · simp [curable_optIso]

/-- For a finite open cover `U` of a scheme `W` quasi-projective over `k`, every closed subscheme
of the disjoint union of the members of `U` is quasi-projective over `k`. -/
private lemma curable_qp_of_cover {k : Type u} [Field k] {W : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} (hW : IsQuasiProjective sW) (ι : Type u) [Finite ι]
    (U : ι → W.Opens) (H : (∐ fun α => (U α).toScheme).IdealSheafData) :
    IsQuasiProjective (H.subschemeι ≫ Limits.Sigma.desc (fun α => (U α).ι) ≫ sW) := by
  haveI : LocallyOfFiniteType sW := hW.1.1
  haveI : QuasiCompact sW := hW.1.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace sW
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian sW
  haveI : IsNoetherian W := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace W := inferInstance
  have hW' : IsHQuasiProjective sW := isHQuasiProjective_of_isQuasiProjective_of_isAffineBase sW hW
  have h1 : ∀ α, IsHQuasiProjective ((U α).ι ≫ sW) := fun α => by
    haveI := curable_qc_ι (U α)
    exact curable_hqp_comp _ _ hW'
  have h2 := curable_hqp_sigma ι (fun α => (U α).toScheme) (fun α => (U α).ι ≫ sW) h1
  have h3 : Limits.Sigma.desc (fun α => (U α).ι) ≫ sW =
      Limits.Sigma.desc (fun α => (U α).ι ≫ sW) :=
    Limits.Sigma.hom_ext _ _ (fun a => by simp)
  rw [h3]
  haveI := curable_qc_closed H.subschemeι
  exact isQuasiProjective_of_isHQuasiProjective _ (curable_hqp_comp _ _ h2)

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- **The maximal order construction is curable.** If `n ≥ 0` and `F'` is a curable order
reduction functor in relative logarithmic dimension `≤ n - 1` (on `𝒞_{n-1}`), then the maximal
order construction `𝓜(F')` is curable on `𝒞_n^max`. -/
@[mmp "lem_tzn1_al_maximal_order_curable"]
public theorem IsCurableLogOrderReductionFunctor.maximalOrderConstruction {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {F' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    (hcur : IsCurableLogOrderReductionFunctor k (n - 1) false F') :
    IsCurableLogOrderReductionFunctor k n true (MMP.maximalOrderConstruction k n F') := by
  unfold IsCurableLogOrderReductionFunctor
  intro C B W sB DB f DW 𝔞 hC hqp
  have hC' : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW) := hC
  haveI : QuasiCompact (f ≫ sB) := hqp.1.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  obtain ⟨𝔡, hfin⟩ := HasMaximalLogOrder.exists_maximalContactDatum_finite hC'.2.1
    (hC'.2.2.2.2 rfl) hC'.2.2.2.1
  haveI := hfin
  let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
  let D := (DW.comap p).radical
  let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
  let Ct : MarkedIdeal H.subscheme :=
    ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
      H.subschemeι, 𝔞.m.factorial⟩
  have hcov := coproduct_cover hC'.2.1 𝔡
  have hcon := coproduct_contact hC'.2.1 𝔡
  haveI : Etale p := hcov.2.2.2.1
  haveI : Surjective p := hcov.2.2.2.2.1
  have hclass := (hcon.2 n hC').2
  have hW' := (hcon.2 n hC').1
  have hHc := hcon.1
  have hqpH : IsQuasiProjective ((H.subschemeι ≫ p ≫ f) ≫ sB) := by
    have := curable_qp_of_cover hqp 𝔡.ι 𝔡.U H
    simpa only [Category.assoc] using this
  obtain ⟨B'', sB'', D'', β, hβ, hmain⟩ :=
    hcur sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct hclass hqpH
  refine ⟨B'', sB'', D'', β, hβ, ?_⟩
  intro W'' g f'' DW'' hbc
  have hC'' := IsNormalizedBaseChange.orderReductionClass hbc hβ hC'.2.1 hC'.2.2.1 hC'.2.2.2.1
    hC'.2.2.2.2
  refine ⟨hC'', ?_⟩
  obtain ⟨𝔡''⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hC''.2.1
    (hC''.2.2.2.2 rfl) hC''.2.2.2.1
  have hbcE := IsNormalizedBaseChange.pullback_of_smooth hbc p
  have htest := IsTestMorphism.of_isNormalizedBaseChange hβ hbcE
  haveI : Etale (Limits.pullback.snd p g) := inferInstance
  haveI : Surjective (Limits.pullback.snd p g) := inferInstance
  have hCE := logOrderReductionClass_comap_of_etale n true hC'' (Limits.pullback.snd p g)
  obtain ⟨hHE, -, -, hCeq⟩ := moc_K (n := n) hW'.2.1 hHc htest hCE.1 hCE.2.1 hCE.2.2.1
  have hbcH := hHc.1.isNormalizedBaseChange_comap hW'.2.1 hβ hbcE
  have hne := (hmain _ _ _ _ hbcH).2
  have h𝔞T : (⟨(𝔞.I.comap g).comap (Limits.pullback.snd p g), 𝔞.m⟩ :
      MarkedIdeal (Limits.pullback p g)) =
      ⟨(𝔞.I.comap p).comap (Limits.pullback.fst p g), 𝔞.m⟩ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Limits.pullback.condition]
  have hstep := moc_cover_step hF' hC'' 𝔡'' (Limits.pullback.snd p g)
    (fT := Limits.pullback.snd p g ≫ f'') (DT := (DW''.comap (Limits.pullback.snd p g)).radical)
    rfl rfl h𝔞T hHE (by convert hne using 3)
  have hne'' := moc_ne_none_of_cover hF' hC'' 𝔡'' 1 (fun _ ↦ Limits.pullback p g)
    (fun _ ↦ Limits.pullback.snd p g)
    (fun w ↦ by
      obtain ⟨y, hy⟩ := (Surjective.surj (f := Limits.pullback.snd p g)) w
      exact ⟨0, y, hy⟩)
    (fun j ↦ ⟨_, _, hstep⟩)
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hne''
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨τ, l⟩, hl⟩⟩ := σ
  have hex := maximalOrderConstruction_eq_some_of_maximalContactDatum hn hF'
    ⟨hC''.1, hC''.2.1, hC''.2.2.1, hC''.2.2.2.1, hC''.2.2.2.2 rfl⟩ 𝔡'' rfl rfl rfl hσ
  obtain ⟨m₂, X₂, fX₂, DX₂, act₂, s₂, S₂, l₂, hl₂, hMeq, -⟩ := hex
  exact fun h ↦ Option.some_ne_none _ (hMeq.symm.trans h)

end MMP

end
