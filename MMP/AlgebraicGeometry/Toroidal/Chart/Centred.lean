module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Toroidal.Chart.FaceModel
public import MMP.Algebra.Group.QuotientRootSection
public import MMP.AlgebraicGeometry.Toric.FaceLocalization
public import MMP.AlgebraicGeometry.Toroidal.Chart.EtaleModelChange
public import MMP.AlgebraicGeometry.Toroidal.Chart.LogDerivationVanishing
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.FaceLocalizationAux
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentsAux
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.BaseChartRestriction

/-!
# Centred toroidal charts

Let `(V, u, Q, θ, m, φ : U ⟶ W, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of
`(W, D_W, f)` at `w` over a field `k` of characteristic zero, and `x ∈ U` a point with `φ(x) = w`.
Write `z_j` and `χ^q` also for the pullbacks to `U` along `ψ` of the coordinates of `𝔸^m` and of
the monomials of `k[Q]`.

Then there are a toroidal chart `(V', u', Q', θ', m', φ', ψ')` at `w` and a point `x' ∈ U'`
over `w` such that `φ' = φ ∘ γ` for an étale `γ : U' ⟶ U` with `γ(x') = x`, the first `m`
coordinates are kept (`ψ'^* z_j = γ^* ψ^* z_j` for `j < m ≤ m'`), every monomial `χ^q` of the
old chart is, up to a unit on `U'`, a monomial `χ^{q'}` of the new one, with `q'` not a unit of
`Q'` whenever `χ^q` vanishes at `x`, and the chart is *centred* at `x'`: every derivation `δ_ℓ`
of the new chart (`ToroidalChartOverBase.exists_basis_pullback_logDerivations`), i.e. every
derivation of `𝒪_{U'}` relative to `B` with `δ_ℓ(z_j) = 0` and `δ_ℓ(χ^q) = ℓ(q) χ^q`, maps every
germ at `x'` into the maximal ideal of `𝒪_{U',x'}`.

## Main results

* `ToroidalChartOverBase.exists_centred_chart`: the existence of a centred toroidal chart refining
  a given one at a given point.

## Implementation notes

* The derivations `δ_ℓ`, `ℓ ∈ L' = Hom_ℤ(Q'ᵍᵖ / θ'ᵍᵖ(ℤ^{r'}), k)`, are given by their defining
  values: a derivation of `𝒪_{U'}` relative to `B` killing the `z_j` and with
  `δ_ℓ(χ^q) = ℓ(q) χ^q` is unique and exists
  (`ToroidalChartOverBase.exists_basis_pullback_logDerivations`), so quantifying over all
  derivations with these values is quantifying over the `δ_ℓ`.
* "`δ_ℓ(g)(x') = 0` for every `g ∈ 𝒪_{U',x'}`" is stated for every section `s` of `𝒪_{U'}` over
  an open neighbourhood of `x'`: the value of `δ_ℓ(s)` in the residue field `κ(x')`
  (`AlgebraicGeometry.Scheme.evaluation`) is zero.
* "`χ^q(ψ(x)) = 0`" is the vanishing at `x` of the pullback `ψ^* χ^q`, which is equivalent since
  `κ(ψ(x)) → κ(x)` is injective.
* The new coordinates are indexed by `Fin m'` with `m ≤ m'`, and the old coordinate `z_j` is the
  new coordinate with index `Fin.castLE` of `j`.
* That `(W, D_W, f)` is log smooth and that `(B, D_B)` is an SNC base are not assumed: the
  construction only modifies the model of the given chart, and the boundary condition of the new
  chart is an equality of scheme-theoretic preimages obtained from that of the old one. The
  characteristic zero hypothesis makes the isogenies of tori in the construction étale; Abramovich
  and Karu work over `k = ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [A. Ogus, *Lectures on logarithmic algebraic geometry*, III.1.2.7]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

namespace MMP

private noncomputable abbrev uMorP {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (W : B.Opens) {n : ℕ} (v : Fin n → Γ(B, W)) :
    W.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin n) →₀ ℕ))) :=
  W.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (W.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin n) ↦ W.topIso.inv (v i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin n) →₀ ℕ)) ⟶ Γ(W.toScheme, ⊤))

private noncomputable abbrev aQP (k : Type u) [Field k] {n : ℕ} {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin n) →₀ ℕ) →+ Q) :
    Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin n) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

private noncomputable abbrev modelP {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (W : B.Opens)
    {n : ℕ} (v : Fin n → Γ(B, W)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin n) →₀ ℕ) →+ Q) (m : ℕ) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (uMorP sB W v) (aQP k θ))

/-- The abstract form of the model change: an open immersion `j : MF ⟶ M`, an étale surjective
`κ : Mt ⟶ MF`, an étale `lam : Mt ⟶ M'`, compatible with the projections and the boundaries. -/
private theorem modelChange_step {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (hx : c.φ.base x = w)
    {MF : Scheme.{u}} (j : MF ⟶ modelP sB c.V c.u c.θ c.m) [IsOpenImmersion j]
    (hxj : c.ψ.base x ∈ Set.range j.base)
    {Mt : Scheme.{u}} (κ : Mt ⟶ MF) [Etale κ] [Surjective κ]
    (V' : B.Opens) {r' : ℕ} (u' : Fin r' → Γ(B, V')) {Q' : Type u} [AddCommMonoid Q']
    (θ' : (ULift.{u} (Fin r') →₀ ℕ) →+ Q') (m' : ℕ)
    (lam : Mt ⟶ modelP sB V' u' θ' m') [Etale lam]
    (hlam : lam ≫ (𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.fst (uMorP sB V' u') (aQP k θ') ≫ V'.ι =
      κ ≫ j ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (uMorP sB c.V c.u) (aQP k c.θ) ≫ c.V.ι)
    (hbd : ((monoidToricBoundary k Q').comap
        ((𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.snd (uMorP sB V' u') (aQP k θ'))).comap lam =
      (((monoidToricBoundary k c.Q).comap
        ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u) (aQP k c.θ))).comap j).comap
          κ) :
    ∃ (U' : Scheme.{u}) (γ : U' ⟶ c.U) (ψt : U' ⟶ Mt) (x' : U'),
      Etale γ ∧ γ.base x' = x ∧ Etale ψt ∧ ψt ≫ κ ≫ j = γ ≫ c.ψ ∧
      Etale (γ ≫ c.φ) ∧ w ∈ Set.range (γ ≫ c.φ).base ∧
      Set.range ((γ ≫ c.φ) ≫ f).base ⊆ (V' : Set B) ∧ Etale (ψt ≫ lam) ∧
      ψt ≫ lam ≫ (𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.fst (uMorP sB V' u') (aQP k θ') ≫ V'.ι =
        (γ ≫ c.φ) ≫ f ∧
      DW.comap (γ ≫ c.φ) =
        ((monoidToricBoundary k Q').comap
          ((𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.snd (uMorP sB V' u') (aQP k θ'))).comap
            (ψt ≫ lam) := by
  haveI := c.etale_ψ
  let M₀ := j.opensRange
  let κ' : Mt ⟶ M₀.toScheme := κ ≫ j.isoOpensRange.hom
  haveI : Etale κ' := by simp only [κ']; infer_instance
  haveI : Surjective κ' := by simp only [κ']; infer_instance
  have hκ' : κ' ≫ M₀.ι = κ ≫ j := by
    simp only [κ', Category.assoc]
    exact congrArg (fun t => κ ≫ t) (Scheme.Hom.isoOpensRange_hom_ι j)
  have hx₀ : c.ψ.base x ∈ M₀ := hxj
  have hγψ : (pullback.fst (c.ψ ∣_ M₀) κ' ≫ (c.ψ ⁻¹ᵁ M₀).ι) ≫ c.ψ =
      pullback.snd (c.ψ ∣_ M₀) κ' ≫ κ ≫ j := by
    have h := congrArg (fun t => t ≫ M₀.ι) (pullback.condition (f := c.ψ ∣_ M₀) (g := κ'))
    simp only [Category.assoc, morphismRestrict_ι, hκ'] at h
    simpa only [Category.assoc] using h
  obtain ⟨h1, ⟨x', hx'⟩, h3, h4, h5, h6, h7, h8⟩ :=
    ToroidalChartOverBase.etale_and_isChart_modelChange c x hx M₀ hx₀ κ' V' u' θ' m' lam
      (by
        have h := congrArg (fun t => t ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
          pullback.fst (uMorP sB c.V c.u) (aQP k c.θ) ≫ c.V.ι) hκ'
        simp only [Category.assoc] at h ⊢
        exact hlam.trans h.symm)
      (by
        refine hbd.trans ?_
        have h1 := Scheme.IdealSheafData.comap_comp ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u) (aQP k c.θ))) κ j
        exact h1.symm.trans (congrArg (fun t => ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u) (aQP k c.θ))).comap t)
            hκ'.symm))
  exact ⟨pullback (c.ψ ∣_ M₀) κ', pullback.fst (c.ψ ∣_ M₀) κ' ≫ (c.ψ ⁻¹ᵁ M₀).ι,
    pullback.snd (c.ψ ∣_ M₀) κ', x', h1, hx', inferInstance, hγψ.symm, h3, h4, h5, h6, h7, h8⟩

private lemma monoSec_add {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) (a b : Q) :
    t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q (a + b))) =
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q a)) *
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q b)) := by
  rw [← map_mul, ← map_mul]
  congr 2
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma monoSec_zero {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) :
    t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q 0)) = 1 := by
  have : AddMonoidAlgebra.of' k Q 0 = 1 := by simp [AddMonoidAlgebra.of'_apply]; rfl
  rw [this]; simp

/-- Naturality of the sections attached to a morphism to `Spec`. -/
private lemma monoSec_comp_specMap {R S : CommRingCat.{u}} {X : Scheme.{u}} (t : X ⟶ Spec S)
    (β : R ⟶ S) (a : R) :
    (t ≫ Spec.map β).appTop ((Scheme.ΓSpecIso R).inv a) =
      t.appTop ((Scheme.ΓSpecIso S).inv (β a)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have := Scheme.ΓSpecIso_inv_naturality β
  have h := congrArg (fun g => g a) (congrArg CommRingCat.Hom.hom this)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [← h]

/-- Evaluation of a pullback of a function of an open `V ⊆ B`. -/
private lemma mem_basicOpen_of_eval_ne_zero {B X : Scheme.{u}} (V : B.Opens) (s : Γ(B, V))
    (g : X ⟶ V.toScheme) (x : X)
    (h : Scheme.evaluation X ⊤ x trivial (g.appTop (V.topIso.inv.hom s)) ≠ 0) :
    (g ≫ V.ι).base x ∈ B.basicOpen s := by
  have h1 := (Scheme.evaluation_ne_zero_iff_mem_basicOpen X (U := ⊤) x trivial _).1 h
  rw [← Scheme.preimage_basicOpen_top] at h1
  exact (aux_mem_basicOpen_topIso_inv V s (g.base x)).1 h1

/-- The monomial `χ^q` of a toroidal chart, as a section over `U`. -/
private noncomputable def chiSec {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c₀ : ToroidalChartOverBase sB DB f DW w) (q : c₀.Q) : Γ(c₀.U, ⊤) :=
  (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
    pullback.snd (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₀.Q))).inv (AddMonoidAlgebra.of' k c₀.Q q))

private lemma chiSec_add {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c₀ : ToroidalChartOverBase sB DB f DW w) (a b : c₀.Q) :
    chiSec c₀ (a + b) = chiSec c₀ a * chiSec c₀ b := monoSec_add _ a b

private lemma chiSec_zero {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c₀ : ToroidalChartOverBase sB DB f DW w) : chiSec c₀ 0 = 1 := monoSec_zero _

private lemma hom_ext_nat_finsupp' {M ι : Type*} [AddCommMonoid M] (f g : (ι →₀ ℕ) →+ M)
    (h : ∀ j, f (Finsupp.single j 1) = g (Finsupp.single j 1)) : f = g := by
  refine Finsupp.addHom_ext fun j n => ?_
  have : (Finsupp.single j n : ι →₀ ℕ) = n • Finsupp.single j 1 := by simp
  rw [this, map_nsmul, map_nsmul, h j]

/-- The open immersion `M_F ⟶ M` induced by a monoid map `Q ⟶ Q₂`. -/
private noncomputable def jMap {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) :
    modelP sB V u (ι.comp θ) m ⟶ modelP sB V u θ m :=
  AffineSpace.map (ULift.{u} (Fin m)) (pullback.map _ _ _ _ (𝟙 _)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (ι.comp θ))) = _
      rw [AddMonoidAlgebra.mapDomainRingHom_comp]))

private lemma jMap_prV {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) :
    jMap sB V u θ ι m ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.fst (uMorP sB V u) (aQP k θ) =
      (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.fst (uMorP sB V u) (aQP k (ι.comp θ)) := by
  rw [← Category.assoc, jMap, AffineSpace.map_over, Category.assoc]
  simp

private lemma jMap_prQ {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) :
    jMap sB V u θ ι m ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k θ) =
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k (ι.comp θ))) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι)) := by
  rw [← Category.assoc, jMap, AffineSpace.map_over, Category.assoc]
  simp

private lemma jMap_coord {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) (i : Fin m) :
    (jMap sB V u θ ι m).appTop (AffineSpace.coord _ ⟨i⟩) = AffineSpace.coord _ ⟨i⟩ :=
  AffineSpace.map_appTop_coord _ _

private lemma exists_of_sub' {M : Type*} [AddCommMonoid M] (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := by
      rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := by
      rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

private lemma lift_of' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

/-- If `θ₀ : ℕ^E → S` lands in a submonoid `S` of a group `A` and is injective on group
completions, so is the composite `ℕ^E → S → A`. -/
private lemma injective_lift_subtype_comp {A : Type*} [AddCommGroup A] (S : AddSubmonoid A)
    {E : Type*} (θ₀ : (E →₀ ℕ) →+ S)
    (hinj : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θ₀))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift (S.subtype.comp θ₀)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, rfl⟩ := exists_of_sub' z
  rw [map_sub, lift_of', lift_of'] at hz
  have h1 : θ₀ a = θ₀ b := Subtype.ext (sub_eq_zero.1 hz)
  have h2 : Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θ₀)
      (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b) = 0 := by
    rw [map_sub, lift_of', lift_of']
    show Algebra.GrothendieckAddGroup.of (θ₀ a) - Algebra.GrothendieckAddGroup.of (θ₀ b) = 0
    rw [h1, sub_self]
  exact hinj (h2.trans (map_zero _).symm)

/-- `χ^{θ(e_i)}` is the pullback of the function `u_i` of the base chart. -/
private lemma chiSec_theta {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c₀ : ToroidalChartOverBase sB DB f DW w) (i : ULift.{u} (Fin c₀.r)) :
    chiSec c₀ (c₀.θ (Finsupp.single i 1)) =
      (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)).appTop
        (c₀.V.topIso.inv (c₀.u i.down)) := by
  have h1 : AddMonoidAlgebra.of' k c₀.Q (c₀.θ (Finsupp.single i 1)) =
      AddMonoidAlgebra.mapDomainRingHom k c₀.θ
        (AddMonoidAlgebra.of' k (ULift.{u} (Fin c₀.r) →₀ ℕ) (Finsupp.single i 1)) := by
    simp [AddMonoidAlgebra.of'_apply]
  unfold chiSec
  rw [h1]
  have h2 := monoSec_comp_specMap (X := c₀.U)
    (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫ pullback.snd (uMorP sB c₀.V c₀.u) (aQP k c₀.θ))
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₀.θ))
    (AddMonoidAlgebra.of' k (ULift.{u} (Fin c₀.r) →₀ ℕ) (Finsupp.single i 1))
  refine h2.symm.trans ?_
  have h3 : (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
      pullback.snd (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₀.θ)) =
      (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)) ≫ uMorP sB c₀.V c₀.u := by
    simp only [Category.assoc]
    rw [← pullback.condition]
  rw [h3]
  have h4 := monoSec_comp_specMap (X := c₀.U)
    ((c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)) ≫ c₀.V.toScheme.toSpecΓ)
    (CommRingCat.ofHom (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫
      (c₀.V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₀.r) →₀ ℕ)) ⟶
        Γ(c₀.V.toScheme, ⊤))
    (AddMonoidAlgebra.of' k (ULift.{u} (Fin c₀.r) →₀ ℕ) (Finsupp.single i 1))
  have e : (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)) ≫ uMorP sB c₀.V c₀.u =
      ((c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)) ≫ c₀.V.toScheme.toSpecΓ) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫
      (c₀.V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₀.r) →₀ ℕ)) ⟶
        Γ(c₀.V.toScheme, ⊤)) := (Category.assoc _ _ _).symm
  rw [e]
  refine h4.trans ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  congr 1
  have h5 : (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫
      (c₀.V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down))
      (AddMonoidAlgebra.of' k (ULift.{u} (Fin c₀.r) →₀ ℕ) (Finsupp.single i 1)) =
      c₀.V.topIso.inv (c₀.u i.down) := MvPolynomial.eval₂Hom_X' _ _ _
  show (c₀.V.toScheme.toSpecΓ.appTop) ((Scheme.ΓSpecIso _).inv
    (CommRingCat.Hom.hom (CommRingCat.ofHom (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫
      (c₀.V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)))
      (AddMonoidAlgebra.of' k (ULift.{u} (Fin c₀.r) →₀ ℕ) (Finsupp.single i 1)))) = _
  rw [CommRingCat.hom_ofHom, h5]
  simp [Scheme.toSpecΓ_appTop]

private lemma mem_basicOpen_monoSec_iff {R : Type u} [CommRing R] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of R)) (a : R) (x : X) :
    x ∈ X.basicOpen (t.appTop ((Scheme.ΓSpecIso (.of R)).inv a)) ↔ a ∉ (t.base x).asIdeal := by
  have e2 : (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv a) =
      PrimeSpectrum.basicOpen a := by
    rw [basicOpen_eq_of_affine]
  rw [← Scheme.preimage_basicOpen_top, e2]
  exact Iff.rfl

/-- Non-vanishing at a point is invariant under pullback. -/
private lemma eval_ne_zero_comp_iff {U' U : Scheme.{u}} (γ : U' ⟶ U) (x' : U') (x : U)
    (hx : γ.base x' = x) (s : Γ(U, ⊤)) :
    Scheme.evaluation U' ⊤ x' trivial (γ.appTop s) ≠ 0 ↔
      Scheme.evaluation U ⊤ x trivial s ≠ 0 := by
  subst hx
  have h := Scheme.Γevaluation_naturality_apply γ x' s
  have hinj : Function.Injective (γ.residueFieldMap x') :=
    (γ.residueFieldMap x').hom.injective
  have h' : (γ.residueFieldMap x') (Scheme.evaluation U ⊤ (γ.base x') trivial s) =
      Scheme.evaluation U' ⊤ x' trivial (γ.appTop s) := h
  rw [← h']
  exact map_ne_zero_iff _ hinj

private lemma jMap_chi {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) (q : Q) :
    (jMap sB V u θ ι m).appTop
      (((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k θ)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) =
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k (ι.comp θ))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₂))).inv (AddMonoidAlgebra.of' k Q₂ (ι q))) := by
  have h1 := monoSec_comp_specMap (X := modelP sB V u (ι.comp θ) m)
    ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k (ι.comp θ)))
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))
    (AddMonoidAlgebra.of' k Q (q))
  have h2 : AddMonoidAlgebra.mapDomainRingHom k ι (AddMonoidAlgebra.of' k Q q) =
      AddMonoidAlgebra.of' k Q₂ (ι q) := by
    simp [AddMonoidAlgebra.of'_apply]
  have h3 := jMap_prQ sB V u θ ι m
  have h4 : (jMap sB V u θ ι m).appTop
      (((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k θ)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) =
      (jMap sB V u θ ι m ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫
        pullback.snd (uMorP sB V u) (aQP k θ)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) := by
    rw [Scheme.Hom.comp_appTop (jMap sB V u θ ι m)
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k θ)),
      CommRingCat.comp_apply]
  rw [h4, h3, h1]
  have h5 : (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))
      (AddMonoidAlgebra.of' k Q q) = AddMonoidAlgebra.of' k Q₂ (ι q) := h2
  rw [h5]

/-- A base change square for `pullback.map`. -/
private theorem isPullback_pullback_map' {V Y A B : Scheme.{u}} (uV : V ⟶ Y) (aQ : A ⟶ Y)
    (h : B ⟶ A) (aF : B ⟶ Y) (haF : h ≫ aQ = aF) :
    IsPullback (pullback.map uV aF uV aQ (𝟙 V) h (𝟙 Y) (by simp)
      (by rw [Category.comp_id]; exact haF.symm)) (pullback.snd uV aF) (pullback.snd uV aQ) h := by
  subst haF
  refine IsPullback.of_right (h₁₂ := pullback.fst uV aQ) (h₂₂ := aQ) ?_ ?_
    (IsPullback.of_hasPullback uV aQ)
  · have : pullback.map uV (h ≫ aQ) uV aQ (𝟙 V) h (𝟙 Y) (by simp)
        (by rw [Category.comp_id]) ≫ pullback.fst uV aQ = pullback.fst uV (h ≫ aQ) := by
      simp
    rw [this]
    exact IsPullback.of_hasPullback uV (h ≫ aQ)
  · simp

private lemma jMap_isPullback {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q Q₂ : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q₂] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (ι : Q →+ Q₂) (m : ℕ) :
    IsPullback (jMap sB V u θ ι m)
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k (ι.comp θ)))
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd (uMorP sB V u) (aQP k θ))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))) := by
  have haF : Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι)) ≫ aQP k θ =
      aQP k (ι.comp θ) := by
    show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι)) ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (ι.comp θ)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AddMonoidAlgebra.mapDomainRingHom_comp]
  exact (AffineSpace.isPullback_map _).paste_vert
    (isPullback_pullback_map' (uMorP sB V u) (aQP k θ)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))) (aQP k (ι.comp θ)) haF)

private lemma range_fst_of_isPullback_scheme {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    Set.range fst.base = f.base ⁻¹' Set.range g.base := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨snd.base p, ?_⟩
    have := congrArg (fun t => t.base p) h.w
    exact this.symm
  · intro hy
    have : y ∈ Set.range (pullback.fst f g).base := by
      rw [Scheme.Pullback.range_fst]; exact hy
    obtain ⟨z, rfl⟩ := this
    refine ⟨h.isoPullback.inv.base z, ?_⟩
    have := congrArg (fun t => t.base z) (h.isoPullback_inv_fst)
    exact this

private lemma exists_finset_closure_eq_of_addSaturated' {Q : Type*} [AddCommMonoid Q]
    [IsToricAddMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated) :
    ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = F := by
  classical
  haveI : IsAddFG F := Helpers_lem_tzn1_qt_boundary_components.isAddFG_of_addSaturated F hF
  obtain ⟨t, ht⟩ := IsAddFG.out (M := F)
  refine ⟨t.image Subtype.val, le_antisymm ?_ ?_⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
    exact y.2
  · intro x hx
    have hxs : (⟨x, hx⟩ : F) ∈ AddSubsemigroup.closure (t : Set F) := by rw [ht]; trivial
    have key : ∀ y : F, y ∈ AddSubsemigroup.closure (t : Set F) →
        (y : Q) ∈ AddSubmonoid.closure ((t.image Subtype.val : Finset Q) : Set Q) := by
      intro y hy
      induction hy using AddSubsemigroup.closure_induction with
      | mem y hy =>
        exact AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, hy, rfl⟩))
      | add y z _ _ hy hz => exact add_mem hy hz
    exact key _ hxs

/-- The primes of `k[Q]` not containing a monomial of a face lie in the image of `k[Q_F]`. -/
private lemma mem_range_comap_toSup {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsToricAddMonoid Q] (F : AddSubmonoid Q) (hF : F.AddSaturated)
    (p : PrimeSpectrum (AddMonoidAlgebra k Q))
    (hp : ∀ f ∈ F, AddMonoidAlgebra.of' k Q f ∉ p.asIdeal) :
    p ∈ Set.range (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F))) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_closure_eq_of_addSaturated' F hF
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = F := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨φ, hφ⟩ :=
    Helpers_lem_tzn1_or_sharp_chart_face_localization.exists_algEquiv_localizationAway_addMonoidAlgebra_sup
      (k := k) F (Subtype.val : s → Q) hg
  letI : Algebra (AddMonoidAlgebra k Q) (AddMonoidAlgebra k
      ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid)) :=
    (AddMonoidAlgebra.mapDomainRingHom k
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F)).toAlgebra
  let ψ : Localization.Away (AddMonoidAlgebra.of' k Q (∑ i : s, (i : Q))) ≃ₐ[AddMonoidAlgebra k Q]
      AddMonoidAlgebra k
      ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid) :=
    { φ.toRingEquiv with
      commutes' := fun a => by
        have h1 := hφ a
        exact h1 }
  haveI : IsLocalization.Away (AddMonoidAlgebra.of' k Q (∑ i : s, (i : Q))) (AddMonoidAlgebra k
      ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid)) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers _) ψ
  have hr := PrimeSpectrum.localization_away_comap_range (AddMonoidAlgebra k
      ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid))
    (AddMonoidAlgebra.of' k Q (∑ i : s, (i : Q)))
  have hmem : p ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k Q (∑ i : s, (i : Q))) :
      Set (PrimeSpectrum (AddMonoidAlgebra k Q))) := by
    have hsum : (∑ i : s, (i : Q)) ∈ F := by
      rw [← hg]
      exact sum_mem fun j _ => AddSubmonoid.subset_closure ⟨j, rfl⟩
    exact hp _ hsum
  rw [← hr] at hmem
  exact hmem

/-- The point `ψ x` lies in the open `M_F`. -/
private lemma psi_mem_range_jMap {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (F : AddSubmonoid c.Q)
    (hF : F.AddSaturated) (hFx : ∀ q ∈ F, Scheme.evaluation c.U ⊤ x trivial (chiSec c q) ≠ 0) :
    c.ψ.base x ∈ Set.range (jMap sB c.V c.u c.θ
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m).base := by
  rw [range_fst_of_isPullback_scheme (jMap_isPullback sB c.V c.u c.θ
    (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m)]
  rw [Set.mem_preimage, Spec.map_base]
  refine mem_range_comap_toSup F hF _ ?_
  intro q hq
  have h1 := (Scheme.evaluation_ne_zero_iff_mem_basicOpen c.U (U := ⊤) x trivial _).1 (hFx q hq)
  have h2 := (mem_basicOpen_monoSec_iff
    (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u) (aQP k c.θ))
    (AddMonoidAlgebra.of' k c.Q q) x).1 h1
  exact h2

private lemma injective_lift_comp_mapDomain {Q' : Type*} [AddCommMonoid Q'] {E E' : Type*}
    (g : E' → E) (hg : Function.Injective g) (θ₀ : (E →₀ ℕ) →+ Q')
    (hinj : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q')).comp θ₀))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q')).comp
        (θ₀.comp (Finsupp.mapDomain.addMonoidHom g)))) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, b, rfl⟩ := exists_of_sub' z
  rw [map_sub, lift_of', lift_of', sub_eq_zero] at hz
  have h2 : Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q')).comp θ₀)
      (Algebra.GrothendieckAddGroup.of (Finsupp.mapDomain g a) -
        Algebra.GrothendieckAddGroup.of (Finsupp.mapDomain g b)) = 0 := by
    rw [map_sub, lift_of', lift_of']
    exact sub_eq_zero.2 hz
  have h3 := hinj (h2.trans (map_zero _).symm)
  have h4 := Algebra.GrothendieckAddGroup.of_injective (sub_eq_zero.1 h3)
  have h5 : a = b := Finsupp.mapDomain_injective hg h4
  rw [h5, sub_self]

private lemma comp2_appTop {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (a ≫ b).appTop s = a.appTop (b.appTop s) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private lemma comp3_appTop {X Y Z T : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (s : Γ(T, ⊤)) : (a ≫ b ≫ c).appTop s = a.appTop (b.appTop (c.appTop s)) := by
  rw [comp2_appTop a (b ≫ c), comp2_appTop b c]

private lemma chiSec_eq_comp {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c₀ : ToroidalChartOverBase sB DB f DW w) {Z : Scheme.{u}} (a : c₀.U ⟶ Z)
    (b : Z ⟶ modelP sB c₀.V c₀.u c₀.θ c₀.m) (h : c₀.ψ = a ≫ b) (q : c₀.Q) :
    chiSec c₀ q = a.appTop (b.appTop
      (((𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫ pullback.snd (uMorP sB c₀.V c₀.u) (aQP k c₀.θ)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₀.Q))).inv
          (AddMonoidAlgebra.of' k c₀.Q q)))) := by
  unfold chiSec
  rw [h]
  rw [comp2_appTop (a ≫ b) _ _, comp2_appTop a b _]

private lemma gamma_chiSec_eq {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {Q₂ : Type u} [AddCommMonoid Q₂] (ι : c.Q →+ Q₂)
    {Mt U' : Scheme.{u}} (κ : Mt ⟶ modelP sB c.V c.u (ι.comp c.θ) c.m) (γ : U' ⟶ c.U)
    (ψt : U' ⟶ Mt) (h : ψt ≫ κ ≫ jMap sB c.V c.u c.θ ι c.m = γ ≫ c.ψ) (q : c.Q) :
    γ.appTop (chiSec c q) = ψt.appTop (κ.appTop
      (((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u)
          (aQP k (ι.comp c.θ))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₂))).inv
          (AddMonoidAlgebra.of' k Q₂ (ι q))))) := by
  have h2 := congrArg (fun t : U' ⟶ modelP sB c.V c.u c.θ c.m => t.appTop
    (((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u) (aQP k c.θ)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q)))) h
  have e1 := (comp3_appTop ψt κ (jMap sB c.V c.u c.θ ι c.m) _).symm.trans
    (h2.trans (comp2_appTop γ c.ψ _))
  have e2 := jMap_chi sB c.V c.u c.θ ι c.m q
  unfold chiSec
  exact (congrArg (fun t => γ.appTop t) (comp2_appTop c.ψ _ _)).trans
    (e1.symm.trans (congrArg (fun t => ψt.appTop (κ.appTop t)) e2))

private lemma range_lift_le_comp_mapDomain {Q' : Type*} [AddCommMonoid Q'] {E E' : Type*}
    (g : E' → E) (hg : Function.Surjective g) (θ₀ : (E →₀ ℕ) →+ Q') :
    (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q')).comp θ₀)).range ≤
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q')).comp
        (θ₀.comp (Finsupp.mapDomain.addMonoidHom g)))).range := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, b, rfl⟩ := exists_of_sub' z
  obtain ⟨a', rfl⟩ := Finsupp.mapDomain_surjective hg a
  obtain ⟨b', rfl⟩ := Finsupp.mapDomain_surjective hg b
  refine ⟨Algebra.GrothendieckAddGroup.of a' - Algebra.GrothendieckAddGroup.of b', ?_⟩
  rw [map_sub, map_sub, lift_of', lift_of', lift_of', lift_of']
  rfl

set_option maxHeartbeats 4000000 in
/-- **Centred charts.** Given a toroidal chart `c` at `w` (over a field of characteristic zero)
and a point `x` of its source over `w`, there are a toroidal chart `c'` at `w`, a point `x'` of
its source and an étale `γ : c'.U ⟶ c.U` with `c'.φ = γ ≫ c.φ` and `γ x' = x`, such that the old
coordinates `z_j` (`j < c.m ≤ c'.m`) pull back to new coordinates, each old monomial `χ^q` pulls
back to a unit times a new monomial `χ^{q'}`, with `q'` not a unit whenever `χ^q` vanishes at `x`,
and every derivation `δ_ℓ` of the chart `c'` (killing the `z_j` and with `δ_ℓ(χ^q) = ℓ(q) χ^q`)
takes values in the maximal ideal at `x'`. -/
@[mmp "lem_tzn1_centred_chart"]
public theorem ToroidalChartOverBase.exists_centred_chart {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (hx : c.φ.base x = w) :
    let χ : (c₀ : ToroidalChartOverBase sB DB f DW w) → c₀.Q → Γ(c₀.U, ⊤) := fun c₀ q ↦
      (c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫ pullback.snd
        (c₀.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c₀.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₀.r) →₀ ℕ)) ⟶
              Γ(c₀.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₀.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₀.Q))).inv (AddMonoidAlgebra.of' k c₀.Q q))
    let z : (c₀ : ToroidalChartOverBase sB DB f DW w) → Fin c₀.m → Γ(c₀.U, ⊤) := fun c₀ j ↦
      c₀.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : (c₀ : ToroidalChartOverBase sB DB f DW w) → k → Γ(c₀.U, ⊤) := fun c₀ a ↦
      (c₀.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    ∃ (c' : ToroidalChartOverBase sB DB f DW w) (x' : c'.U) (γ : c'.U ⟶ c.U) (_ : Etale γ)
      (hm : c.m ≤ c'.m),
      c'.φ = γ ≫ c.φ ∧ γ.base x' = x ∧ c'.φ.base x' = w ∧
      (∀ j : Fin c.m, z c' (Fin.castLE hm j) = γ.appTop (z c j)) ∧
      (∀ q : c.Q, ∃ (q' : c'.Q) (ε : Γ(c'.U, ⊤)ˣ),
        γ.appTop (χ c q) = ε * χ c' q' ∧
          (Scheme.evaluation _ ⊤ x trivial (χ c q) = 0 → ¬ IsAddUnit q')) ∧
      ∀ (ℓ : (Algebra.GrothendieckAddGroup c'.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c'.Q)).comp c'.θ)).range) →+ k)
        (D : (PresheafOfModulesOfCommRing.unit c'.U.presheaf).Derivation (c'.φ ≫ f).c),
        (∀ j, D.d (X := op ⊤) (z c' j) = 0) →
        (∀ q, D.d (X := op ⊤) (χ c' q) =
          const c' (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ c' q) →
        ∀ (U₁ : c'.U.Opens) (hx' : x' ∈ U₁) (s : Γ(c'.U, U₁)),
          Scheme.evaluation _ U₁ x' hx' (D.d (X := op U₁) s) = 0 := by
  intro χ z const
  classical
  have hχ : ∀ (c₀ : ToroidalChartOverBase sB DB f DW w) (q : c₀.Q), χ c₀ q = chiSec c₀ q :=
    fun _ _ => rfl
  let F : AddSubmonoid c.Q :=
    { carrier := {q | Scheme.evaluation _ ⊤ x trivial (chiSec c q) ≠ 0}
      zero_mem' := by
        show Scheme.evaluation _ ⊤ x trivial (chiSec c 0) ≠ 0
        rw [chiSec_zero, map_one]; exact one_ne_zero
      add_mem' := by
        intro a b ha hb
        show Scheme.evaluation _ ⊤ x trivial (chiSec c (a + b)) ≠ 0
        rw [chiSec_add, map_mul]; exact mul_ne_zero ha hb }
  have hFmem : ∀ q, q ∈ F ↔ Scheme.evaluation _ ⊤ x trivial (chiSec c q) ≠ 0 :=
    fun q => Iff.rfl
  have hFsat : F.AddSaturated := by
    intro a b hab
    rw [hFmem, chiSec_add, map_mul] at hab
    exact ⟨fun h => hab (by rw [h, zero_mul]), fun h => hab (by rw [h, mul_zero])⟩
  have hb : ∀ i, c.θ (Finsupp.single i 1) ∈ F → f.base w ∈ B.basicOpen (c.u i.down) := by
    intro i hi
    have h := (hFmem _).1 hi
    rw [chiSec_theta] at h
    have h1 := mem_basicOpen_of_eval_ne_zero c.V (c.u i.down)
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (uMorP sB c.V c.u) (aQP k c.θ)) x h
    have e : (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c.V c.u) (aQP k c.θ)) ≫ c.V.ι = c.φ ≫ f := by
      have := c.pr_comp_ψ
      simpa only [Category.assoc] using this
    have h2 : ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
        pullback.fst (uMorP sB c.V c.u) (aQP k c.θ)) ≫ c.V.ι).base x = f.base w := by
      have := congrArg (fun t => t.base x) e
      refine this.trans ?_
      show f.base (c.φ.base x) = _
      rw [hx]
    rw [h2] at h1
    exact h1
  obtain ⟨hGF, hQFtoric, hQFunits, hQFbij, K, hKG, htf, ⟨KH, K₁, hsup, hdisj, hHKH, hfin, hfree,
    hfinite⟩, Q', rfl, hQ'toric, hQ'units, θ0, hθ0val, hθ0inj, hθ0nu, hθ0d⟩ :=
    IsToricAddMonoid.exists_addSubgroup_face_localization c.θ c.injective_gp F hFsat
  let G : AddSubgroup (Algebra.GrothendieckAddGroup c.Q) :=
    AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set c.Q))
  let QF : AddSubmonoid (Algebra.GrothendieckAddGroup c.Q) :=
    AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := c.Q)) ⊔ G.toAddSubmonoid
  haveI : IsToricAddMonoid ↥QF := hQFtoric
  haveI : IsToricAddMonoid ↥(QF.map (QuotientAddGroup.mk' K)) := hQ'toric
  haveI : IsAddTorsionFree (Algebra.GrothendieckAddGroup c.Q ⧸ K) := htf
  haveI : Finite {i : ULift.{u} (Fin c.r) // c.θ (Finsupp.single i 1) ∉ F} := inferInstance
  let r' : ℕ := Nat.card {i : ULift.{u} (Fin c.r) // c.θ (Finsupp.single i 1) ∉ F}
  let e : Fin r' ≃ {i : ULift.{u} (Fin c.r) // c.θ (Finsupp.single i 1) ∉ F} :=
    (Finite.equivFin _).symm
  let θ' : (ULift.{u} (Fin r') →₀ ℕ) →+ ↥(QF.map (QuotientAddGroup.mk' K)) :=
    θ0.comp (Finsupp.mapDomain.addMonoidHom (fun a : ULift.{u} (Fin r') => e a.down))
  have hθ'val : ∀ i : ULift.{u} (Fin r'),
      (θ' (Finsupp.single i 1) : Algebra.GrothendieckAddGroup c.Q ⧸ K) =
      QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of
        (c.θ (Finsupp.single (e i.down).1 1))) := by
    intro i
    have e1 : θ' (Finsupp.single i 1) = θ0 (Finsupp.single (e i.down) 1) := by
      show θ0 (Finsupp.mapDomain (fun a : ULift.{u} (Fin r') => e a.down)
        (Finsupp.single i 1)) = _
      rw [Finsupp.mapDomain_single]
    rw [e1]
    exact hθ0val _
  haveI : AddMonoid.FG c.Q := inferInstance
  let ϑ : ({i : ULift.{u} (Fin c.r) // c.θ (Finsupp.single i 1) ∉ F} →₀ ℕ) →+ c.Q :=
    c.θ.comp (Finsupp.mapDomain.addMonoidHom (Subtype.val))
  have hϑ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      (((QuotientAddGroup.mk' K).comp (Algebra.GrothendieckAddGroup.of (M := c.Q))).comp ϑ)) := by
    have h1 := injective_lift_subtype_comp (QF.map (QuotientAddGroup.mk' K)) θ0 hθ0inj
    have h2 : (QF.map (QuotientAddGroup.mk' K)).subtype.comp θ0 =
        ((QuotientAddGroup.mk' K).comp (Algebra.GrothendieckAddGroup.of (M := c.Q))).comp ϑ := by
      refine hom_ext_nat_finsupp' _ _ fun i => ?_
      show ((θ0 (Finsupp.single i 1) : ↥(QF.map (QuotientAddGroup.mk' K))) :
        Algebra.GrothendieckAddGroup c.Q ⧸ K) = _
      rw [hθ0val i]
      show _ = (QuotientAddGroup.mk' K) (Algebra.GrothendieckAddGroup.of
        (c.θ (Finsupp.mapDomain Subtype.val (Finsupp.single i 1))))
      rw [Finsupp.mapDomain_single]
      rfl
    rw [← h2]
    exact h1
  obtain ⟨N, hNpos, πN, s, hπN, hker, hs, hπs, -⟩ :=
    exists_root_section_quotientAddGroup (P := c.Q) K ϑ hϑ
  let ι : Algebra.GrothendieckAddGroup c.Q →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup c.Q :=
    (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup c.Q) 1).toAddMonoidHom
  let KN : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup c.Q) :=
    (K.map ι).comap (nsmulAddMonoidHom N)
  let s' : (Algebra.GrothendieckAddGroup c.Q ⧸ K) →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup c.Q :=
    (ι.range ⊔ KN).subtype.comp s
  have hs₁ : ∀ i : {i : ULift.{u} (Fin c.r) // c.θ (Finsupp.single i 1) ∉ F},
      s' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i.1 1)))) =
        ι (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i.1 1))) := by
    intro i
    have h := hs i
    have e1 : ϑ (Finsupp.single i 1) = c.θ (Finsupp.single i.1 1) := by
      show c.θ (Finsupp.mapDomain Subtype.val (Finsupp.single i 1)) = _
      rw [Finsupp.mapDomain_single]
    rw [e1] at h
    exact h
  have hs₂ : ∀ x, ι x - s' (QuotientAddGroup.mk x) ∈ KN := by
    intro x
    let y : ↥(ι.range ⊔ KN) := ⟨ι x, AddSubgroup.mem_sup_left ⟨x, rfl⟩⟩
    have h1 : πN y = QuotientAddGroup.mk x := hπN y x 0 (zero_mem _) (by
      show ι x = ι x + 0
      rw [add_zero])
    have h2 : πN (s (QuotientAddGroup.mk x)) = QuotientAddGroup.mk x :=
      DFunLike.congr_fun hπs _
    have h3 : πN (y - s (QuotientAddGroup.mk x)) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    exact (hker _).1 h3
  let V' : B.Opens :=
    B.basicOpen (∏ᶠ (i : ULift.{u} (Fin c.r)) (_ : c.θ (Finsupp.single i 1) ∈ F), c.u i.down)
  let u' : Fin r' → Γ(B, V') := fun i ↦
    B.presheaf.map (homOfLE (B.basicOpen_le _)).op (c.u (e i).1.down)
  have key := IsBaseChart.exists_finiteEtale_faceModel c.isBaseChart c.θ c.injective_gp c.m F
    hFsat hb K KH K₁ hKG htf hsup hdisj hHKH hfin (Module.finrank ℤ K₁) rfl r' e θ' hθ'val N
    hNpos s' hs₁ hs₂
  obtain ⟨hVchart, hjopen, Mt, κ, lam, hκfin, hκet, hκsurj, hlamet, hpr, hzz, hχq, hbd⟩ := key
  haveI hκet' : @Etale Mt (modelP sB c.V c.u
      ((Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F).comp c.θ) c.m) κ := hκet
  haveI hκsurj' : @Surjective Mt (modelP sB c.V c.u
      ((Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F).comp c.θ) c.m) κ := hκsurj
  haveI hlamet' : @Etale Mt (modelP sB V' u' θ' (c.m + Module.finrank ℤ K₁)) lam := hlamet
  haveI hjo : IsOpenImmersion (jMap sB c.V c.u c.θ
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m) := hjopen
  have hlam : lam ≫ (𝔸(ULift.{u} (Fin (c.m + Module.finrank ℤ K₁)); _) ↘ _) ≫
      pullback.fst (uMorP sB V' u') (aQP k θ') ≫ V'.ι =
      κ ≫ jMap sB c.V c.u c.θ (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m ≫
        (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst (uMorP sB c.V c.u) (aQP k c.θ) ≫
          c.V.ι := by
    have h1 := jMap_prV sB c.V c.u c.θ
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m
    have h2 := congrArg (fun t => κ ≫ t ≫ c.V.ι) h1
    simp only [Category.assoc] at h2 ⊢
    exact hpr.trans h2.symm
  obtain ⟨U', γ, ψt, x', hγet, hγx', hψtet, hψtκ, hφet, hwr, hrg, hψ'et, hpr', hcomap⟩ :=
    modelChange_step c x hx
      (jMap sB c.V c.u c.θ (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m)
      (psi_mem_range_jMap c x F hFsat (fun q hq => (hFmem q).1 hq)) κ V' u' θ'
      (c.m + Module.finrank ℤ K₁) lam hlam hbd
  have hθ'inj : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := ↥(QF.map (QuotientAddGroup.mk' K)))).comp θ')) :=
    injective_lift_comp_mapDomain (fun a : ULift.{u} (Fin r') => e a.down)
      (fun a b h => ULift.ext (e.injective h)) θ0 hθ0inj
  have hθ'nu : ∀ i : ULift.{u} (Fin r'), ¬ IsAddUnit (θ' (Finsupp.single i 1)) := by
    intro i
    have e1 : θ' (Finsupp.single i 1) = θ0 (Finsupp.single (e i.down) 1) := by
      show θ0 (Finsupp.mapDomain (fun a : ULift.{u} (Fin r') => e a.down)
        (Finsupp.single i 1)) = _
      rw [Finsupp.mapDomain_single]
    rw [e1]
    exact hθ0nu _
  let c' : ToroidalChartOverBase sB DB f DW w :=
    { V := V', r := r', u := u', isBaseChart := hVchart
      Q := ↥(QF.map (QuotientAddGroup.mk' K)), θ := θ', injective_gp := hθ'inj
      not_isAddUnit := hθ'nu, m := c.m + Module.finrank ℤ K₁
      U := U', φ := γ ≫ c.φ, etale_φ := hφet, mem_range := hwr, range_subset := hrg
      ψ := ψt ≫ lam, etale_ψ := hψ'et, pr_comp_ψ := hpr', comap_eq := hcomap }
  have hφx' : (γ ≫ c.φ).base x' = w := by
    show c.φ.base (γ.base x') = w
    rw [hγx', hx]
  let ιF := Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F
  let κ₂ : Mt ⟶ modelP sB c.V c.u (ιF.comp c.θ) c.m := κ
  let XF : ↥QF → Γ(Mt, ⊤) := fun q => κ₂.appTop
    (((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uMorP sB c.V c.u)
        (aQP k (ιF.comp c.θ))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k ↥QF))).inv (AddMonoidAlgebra.of' k ↥QF q)))
  have hXFadd : ∀ a b : ↥QF, XF (a + b) = XF a * XF b := fun a b =>
    (congrArg (fun t => κ₂.appTop t) (monoSec_add ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
      pullback.snd (uMorP sB c.V c.u) (aQP k (ιF.comp c.θ))) a b)).trans (map_mul _ _ _)
  have hγχ : ∀ q : c.Q, γ.appTop (chiSec c q) = ψt.appTop (XF (ιF q)) := fun q =>
    gamma_chiSec_eq c ιF κ γ ψt hψtκ q
  refine ⟨c', x', γ, hγet, Nat.le_add_right _ _, rfl, hγx', hφx', ?_, ?_, ?_⟩
  · intro j
    have h2 := congrArg (fun t : U' ⟶ modelP sB c.V c.u c.θ c.m =>
      t.appTop (AffineSpace.coord _ (⟨j⟩ : ULift.{u} (Fin c.m)))) hψtκ
    have e1 := (comp3_appTop ψt κ (jMap sB c.V c.u c.θ
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m)
      (AffineSpace.coord _ (⟨j⟩ : ULift.{u} (Fin c.m)))).symm.trans
      (h2.trans (comp2_appTop γ c.ψ _))
    have e2 := jMap_coord sB c.V c.u c.θ
      (Helpers_lem_tzn1_or_sharp_chart_face_localization.toSup F) c.m j
    exact (comp2_appTop ψt lam _).trans ((congrArg (fun t => ψt.appTop t) (hzz j)).trans
      ((congrArg (fun t => ψt.appTop (κ.appTop t)) e2.symm).trans e1))
  · intro q
    let qF : ↥QF := ιF q
    let q' : ↥(QF.map (QuotientAddGroup.mk' K)) :=
      ⟨QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q), ⟨qF.1, qF.2, rfl⟩⟩
    obtain ⟨ε, hε⟩ := hχq qF q' rfl
    refine ⟨q', Units.map (ψt.appTop.hom.toMonoidHom) ε, ?_, ?_⟩
    · have h1 := hγχ q
      have h3 := chiSec_eq_comp c' ψt lam rfl q'
      refine h1.trans ((congrArg (fun t => ψt.appTop t) hε).trans ((map_mul _ _ _).trans ?_))
      exact (mul_comm _ _).trans (congrArg₂ (· * ·) rfl h3.symm)
    · intro h0 hu
      obtain ⟨g, hg, hgq⟩ := (hQ'units q').1 hu
      have h2 : Algebra.GrothendieckAddGroup.of q - g ∈ K :=
        QuotientAddGroup.eq_iff_sub_mem.1 hgq.symm
      have h3 : Algebra.GrothendieckAddGroup.of q ∈ G := by
        have h4 := add_mem (hKG h2) hg
        have h5 : Algebra.GrothendieckAddGroup.of q - g + g =
            Algebra.GrothendieckAddGroup.of q := sub_add_cancel _ _
        rw [h5] at h4
        exact h4
      exact ((hFmem q).1 ((hGF q).1 h3)) h0
  · intro ℓ D hDz hDχ U₁ hx' s
    refine ToroidalChartOverBase.evaluation_derivation_eq_zero c' x'
      ((ℓ.comp (QuotientAddGroup.mk' _)).comp (Algebra.GrothendieckAddGroup.of (M := c'.Q)))
      D hDz hDχ ?_ U₁ hx' s
    intro q' hne
    show ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q')) = 0
    obtain ⟨w₀, hw₀, hw₀q⟩ := (AddSubmonoid.mem_map).1 q'.2
    let qF : ↥QF := ⟨w₀, hw₀⟩
    obtain ⟨ε, hε⟩ := hχq qF q' hw₀q.symm
    have h3 := chiSec_eq_comp c' ψt lam rfl q'
    have hne2 : Scheme.evaluation U' ⊤ x' trivial (ψt.appTop (XF qF)) ≠ 0 := by
      have e : ψt.appTop (XF qF) = _ :=
        (congrArg (fun t => ψt.appTop t) hε).trans (map_mul _ _ _)
      rw [e, map_mul]
      refine mul_ne_zero ?_ ?_
      · intro h
        exact hne ((congrArg (fun t => Scheme.evaluation U' ⊤ x' trivial t) h3).trans h)
      · exact ((ε.isUnit.map ψt.appTop.hom).map
          (Scheme.evaluation U' ⊤ x' trivial).hom).ne_zero
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.1 hw₀
    obtain ⟨q₁, rfl⟩ := hy
    have hzQF : z ∈ QF := AddSubmonoid.mem_sup_right hz
    have hqF : qF = ιF q₁ + ⟨z, hzQF⟩ := Subtype.ext hyz.symm
    have hXq : XF qF = XF (ιF q₁) * XF ⟨z, hzQF⟩ := by
      rw [hqF]
      exact hXFadd _ _
    have hA : Scheme.evaluation U' ⊤ x' trivial (ψt.appTop (XF (ιF q₁))) ≠ 0 := by
      intro h0
      apply hne2
      rw [hXq, map_mul, map_mul, h0, zero_mul]
    have hq1 : q₁ ∈ F := by
      have h1 := hγχ q₁
      rw [hFmem]
      refine (eval_ne_zero_comp_iff γ x' x hγx' (chiSec c q₁)).1 ?_
      rw [h1]
      exact hA
    have hof : Algebra.GrothendieckAddGroup.of q₁ ∈ G := (hGF q₁).2 hq1
    have hw₀G : w₀ ∈ G := by
      rw [← hyz]
      exact add_mem hof hz
    have hunit' : IsAddUnit q' := (hQ'units q').2 ⟨w₀, hw₀G, hw₀q⟩
    obtain ⟨n, hn, hnr⟩ := hθ0d q' hunit'
    have hnr' := range_lift_le_comp_mapDomain (fun a : ULift.{u} (Fin r') => e a.down)
      (fun b => ⟨⟨e.symm b⟩, e.apply_symm_apply b⟩) θ0 hnr
    have hz0 : ℓ (QuotientAddGroup.mk (n • Algebra.GrothendieckAddGroup.of q')) = 0 := by
      have h6 := (QuotientAddGroup.eq_zero_iff (n • Algebra.GrothendieckAddGroup.of q')).2 hnr'
      exact (congrArg ℓ h6).trans (map_zero ℓ)
    have h5 : n • ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q')) = 0 := by
      rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul]
      exact hz0
    exact (smul_eq_zero.1 h5).resolve_left (by omega)

end MMP
